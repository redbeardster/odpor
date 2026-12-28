theory Opdr_Clocks
  imports Opdr_Traces
begin

text \<open>
  Vector clocks for the SC fragment, following the update scheme of
  \<open>src/main.rs\<close>: program-order inheritance, merge with the last write
  of the accessed resource, and for writes also with the clocks of
  reads since that write. A read stores its full event clock in the
  resource read clock. Times are 1-based execution indices.
\<close>

text \<open>
  Эта теория задаёт векторные часы для фрагмента последовательной
  согласованности. Сначала вводятся операции над часами, состояние часов
  и шаг обновления по схеме проверщика. Затем повтор исполнения строит
  список аннотированных событий. Отношение \<open>hb\<close> задаёт happens-before,
  а предикат \<open>sees\<close> читает его по компонентам часов. Структурный инвариант
  \<open>clock_struct\<close> и полный инвариант \<open>clock_inv\<close> связывают состояние часов
  с исполнением. Инвариант происхождения \<open>clock_origin\<close> объясняет, откуда
  берутся ненулевые компоненты. Главный результат: на успешном повторе
  \<open>sees\<close> совпадает с \<open>hb\<close>. В конце разобран пример, где запись сохраняет
  в часах сведения о предыдущих чтениях.
\<close>

section \<open>Векторные часы и операции над ними\<close>

text \<open>
  Векторные часы — функция из идентификатора процесса в натуральное время.
  Компонента \<open>vc p\<close> хранит наибольшее известное время события процесса \<open>p\<close>.
  Это основная структура, по которой проверщик решает happens-before.
\<close>

type_synonym vclock = "pid \<Rightarrow> nat"

text \<open>
  Нулевые часы: ни один процесс ещё не наблюдался. Ими инициализируются
  часы процессов, записи и чтения до первого события.
\<close>

definition vc_zero :: vclock where
  "vc_zero = (\<lambda>_. 0)"

text \<open>
  Покомпонентное слияние часов берёт максимум. Так событие наследует
  сведения из часов процесса, последней записи и чтений текущей эпохи.
\<close>

definition vc_merge :: "vclock \<Rightarrow> vclock \<Rightarrow> vclock" where
  "vc_merge u v = (\<lambda>p. max (u p) (v p))"

text \<open>
  Тик записывает в компоненту процесса \<open>p\<close> время \<open>t\<close> текущего события.
  После тика собственные часы события совпадают с его временем исполнения.
\<close>

definition vc_tick :: "pid \<Rightarrow> nat \<Rightarrow> vclock \<Rightarrow> vclock" where
  "vc_tick p t vc = vc(p := t)"

text \<open>
  Порядок часов: каждая компонента первого вектора не больше соответствующей
  компоненты второго. Этот порядок выражает монотонность happens-before.
\<close>

definition vc_le :: "vclock \<Rightarrow> vclock \<Rightarrow> bool" where
  "vc_le u v \<longleftrightarrow> (\<forall>p. u p \<le> v p)"

text \<open>Следующие леммы — алгебраические свойства слияния, порядка и тика. Они нужны, чтобы упрощать шаг часов и сравнивать векторы.\<close>

text \<open>Слияние часов коммутативно.\<close>
lemma vc_merge_comm: "vc_merge u v = vc_merge v u"
  by (simp add: vc_merge_def max.commute)

text \<open>Слияние часов ассоциативно.\<close>
lemma vc_merge_assoc: "vc_merge (vc_merge u v) w = vc_merge u (vc_merge v w)"
  by (simp add: vc_merge_def max.assoc)

text \<open>Слияние часов с самими собой ничего не меняет.\<close>
lemma vc_merge_idem: "vc_merge u u = u"
  by (simp add: vc_merge_def)

text \<open>Слияние с нулевыми часами слева ничего не меняет.\<close>
lemma vc_merge_zero_left: "vc_merge vc_zero v = v"
  by (simp add: vc_merge_def vc_zero_def)

text \<open>Слияние с нулевыми часами справа ничего не меняет.\<close>
lemma vc_merge_zero_right: "vc_merge u vc_zero = u"
  by (simp add: vc_merge_def vc_zero_def)

text \<open>Порядок часов рефлексивен.\<close>
lemma vc_le_refl: "vc_le u u"
  by (simp add: vc_le_def)

text \<open>Левый аргумент не превосходит результат слияния.\<close>
lemma vc_le_merge_left: "vc_le u (vc_merge u v)"
  by (simp add: vc_le_def vc_merge_def)

text \<open>Правый аргумент не превосходит результат слияния.\<close>
lemma vc_le_merge_right: "vc_le v (vc_merge u v)"
  by (simp add: vc_le_def vc_merge_def)

text \<open>Слияние монотонно относительно порядка часов.\<close>
lemma vc_merge_mono:
  "vc_le u u' \<Longrightarrow> vc_le v v' \<Longrightarrow> vc_le (vc_merge u v) (vc_merge u' v')"
  by (auto simp: vc_le_def vc_merge_def intro: order_trans max.coboundedI1 max.coboundedI2)

text \<open>После тика компонента процесса равна записанному времени.\<close>
lemma vc_tick_ge: "vc_tick p t vc p = t"
  by (simp add: vc_tick_def)

section \<open>Состояние часов и шаг обновления\<close>

text \<open>
  Состояние часов хранит три семейства векторов: текущие часы каждого
  процесса, часы последней записи каждого ресурса и часы чтений ресурса
  с момента последней записи. Это состояние сопровождает исполнение.
\<close>

datatype clock_state =
  ClockState
    (cs_proc: "pid \<Rightarrow> vclock")
    (cs_write: "resource \<Rightarrow> vclock")
    (cs_read: "resource \<Rightarrow> vclock")

text \<open>
  Начальное состояние часов: все процессы, записи и чтения имеют нулевые
  часы. С него начинается повтор любого исполнения.
\<close>

definition clock0 :: clock_state where
  "clock0 = ClockState (\<lambda>_. vc_zero) (\<lambda>_. vc_zero) (\<lambda>_. vc_zero)"

text \<open>
  Шаг часов для процесса \<open>p\<close>, операции \<open>a\<close> и времени \<open>t\<close>. Сначала берутся
  часы процесса. Для нелокального ресурса они сливаются с часами последней
  записи. Если операция — запись, результат ещё сливается с часами чтений
  текущей эпохи. Затем компонента \<open>p\<close> ставится равной \<open>t\<close>. Часы процесса
  обновляются новым вектором. Запись запоминает этот вектор и обнуляет
  часы чтений. Чтение сливает свои часы с часами события. Локальная
  операция не трогает часы ресурсов. Функция возвращает новое состояние
  и часы события.
\<close>

definition clock_step :: "pid \<Rightarrow> op \<Rightarrow> nat \<Rightarrow> clock_state \<Rightarrow> clock_state \<times> vclock" where
  "clock_step p a t C =
     (let vc0 = cs_proc C p;
          r = resource_of a;
          vc1 = (if r = RLocal then vc0 else vc_merge vc0 (cs_write C r));
          vc2 = (if r \<noteq> RLocal \<and> is_write a then vc_merge vc1 (cs_read C r) else vc1);
          vc = vc_tick p t vc2;
          proc' = (cs_proc C)(p := vc);
          write' = (if r \<noteq> RLocal \<and> is_write a then (cs_write C)(r := vc) else cs_write C);
          read' = (if r = RLocal then cs_read C
                   else if is_write a then (cs_read C)(r := vc_zero)
                   else (cs_read C)(r := vc_merge (cs_read C r) vc))
      in (ClockState proc' write' read', vc))"

text \<open>
  Аннотированное событие хранит процесс, операцию, время исполнения и
  векторные часы после шага. По этим полям позже определяются \<open>hb\<close> и \<open>sees\<close>.
\<close>

datatype vc_event =
  VcEvent (ev_pid: pid) (ev_op: op) (ev_time: nat) (ev_vc: vclock)

section \<open>Повтор исполнения с аннотацией часов\<close>

text \<open>
  Повтор исполнения по списку процессов. Пустой список ничего не меняет.
  Для головы списка берётся следующая операция процесса; если её нет или
  она не разрешена, повтор неуспешен. Иначе выполняется шаг часов со
  временем \<open>Suc d\<close>, операция исполняется, и повтор продолжается с
  увеличенным индексом. Успех возвращает список событий, конечное
  состояние программы и конечное состояние часов.
\<close>

fun replay
  :: "program \<Rightarrow> state \<Rightarrow> clock_state \<Rightarrow> nat \<Rightarrow> pid list \<Rightarrow>
      (vc_event list \<times> state \<times> clock_state) option"
where
  "replay P s C d [] = Some ([], s, C)"
| "replay P s C d (p # ps) =
     (case next_op P p s of
        None \<Rightarrow> None
      | Some a \<Rightarrow>
          if \<not> enabled_op P p a s then None
          else
            (case clock_step p a (Suc d) C of
               (C', vc) \<Rightarrow>
                 (case replay P (exec_op p a s) C' (Suc d) ps of
                    None \<Rightarrow> None
                  | Some (es, s', C'') \<Rightarrow>
                      Some (VcEvent p a (Suc d) vc # es, s', C''))))"

text \<open>
  Повтор с нулевых часов и нулевого индекса, который возвращает только
  список событий. Этой формой пользуются последующие теории DPOR.
\<close>

definition replay0 :: "program \<Rightarrow> state \<Rightarrow> pid list \<Rightarrow> vc_event list option" where
  "replay0 P s w =
     (case replay P s clock0 0 w of
        None \<Rightarrow> None
      | Some (es, _, _) \<Rightarrow> Some es)"

text \<open>
  Вторая компонента шага часов — тик вектора, полученного слиянием часов
  процесса, последней записи и, для записи, чтений эпохи. Лемма раскрывает
  определение \<open>clock_step\<close> для последующих оценок компонент.
\<close>

lemma clock_step_snd:
  "snd (clock_step p a t C) = vc_tick p t
     (let vc0 = cs_proc C p;
          r = resource_of a;
          vc1 = (if r = RLocal then vc0 else vc_merge vc0 (cs_write C r))
      in if r \<noteq> RLocal \<and> is_write a then vc_merge vc1 (cs_read C r) else vc1)"
  by (simp add: clock_step_def Let_def)

text \<open>
  После шага собственная компонента часов равна переданному времени \<open>t\<close>.
  Это обеспечивает совпадение часов события с его временем.
\<close>

lemma clock_step_time:
  "snd (clock_step p a t C) p = t"
  by (simp add: clock_step_snd vc_tick_def)

text \<open>
  Успешный повтор влечёт успешное исполнение того же списка процессов и
  то же конечное состояние программы. Часы не меняют семантику шагов.
\<close>

lemma replay_run:
  "replay P s C d w = Some (es, s', C') \<Longrightarrow> run P s w = Some s'"
proof (induct w arbitrary: s C d es s' C')
  case Nil
  then show ?case by simp
next
  case (Cons p ps)
  from Cons.prems obtain a where nxt: "next_op P p s = Some a"
    by (auto split: option.splits if_splits)
  have en: "enabled_op P p a s"
    using Cons.prems nxt by (auto split: option.splits if_splits)
  obtain C1 vc where stepc: "clock_step p a (Suc d) C = (C1, vc)"
    by (cases "clock_step p a (Suc d) C") auto
  have rest: "\<exists>es'. replay P (exec_op p a s) C1 (Suc d) ps = Some (es', s', C') \<and>
                    es = VcEvent p a (Suc d) vc # es'"
    using Cons.prems nxt en stepc by (auto split: option.splits)
  then obtain es' where
      rec: "replay P (exec_op p a s) C1 (Suc d) ps = Some (es', s', C')"
    and es: "es = VcEvent p a (Suc d) vc # es'"
    by blast
  have "step P p s = Some (exec_op p a s)"
    using nxt en by (simp add: step_def)
  moreover have "run P (exec_op p a s) ps = Some s'"
    using Cons.hyps rec by blast
  ultimately show ?case by simp
qed

text \<open>
  Если исполнение списка процессов успешно, то повтор с любых часов и
  любого индекса тоже успешен и даёт то же конечное состояние программы.
  Поэтому часы можно строить для всякого допустимого исполнения.
\<close>

lemma run_replay:
  "run P s w = Some s' \<Longrightarrow> \<exists>es C'. replay P s C d w = Some (es, s', C')"
proof (induct w arbitrary: s C d s')
  case Nil
  then show ?case by simp
next
  case (Cons p ps)
  from Cons.prems obtain s1 where step: "step P p s = Some s1" and rest: "run P s1 ps = Some s'"
    by (auto split: option.splits)
  from step obtain a where
      nxt: "next_op P p s = Some a"
    and en: "enabled_op P p a s"
    and s1: "s1 = exec_op p a s"
    by (auto simp: step_def split: option.splits if_splits)
  obtain C1 vc where cs: "clock_step p a (Suc d) C = (C1, vc)"
    by (cases "clock_step p a (Suc d) C") simp
  obtain es C' where rec: "replay P s1 C1 (Suc d) ps = Some (es, s', C')"
    using Cons.hyps rest by blast
  show ?case
    using nxt en cs s1 rec by simp
qed

text \<open>
  Число аннотированных событий равно длине повторённого списка процессов.
  Индексы событий поэтому совпадают с индексами шагов.
\<close>

lemma replay_length:
  "replay P s C d w = Some (es, s', C') \<Longrightarrow> length es = length w"
  by (induct w arbitrary: s C d es s' C')
    (auto split: option.splits prod.splits if_splits)

text \<open>
  Время события с индексом \<open>i\<close> равно \<open>Suc (d + i)\<close>: времена идут подряд
  и начинаются с единицы при \<open>d = 0\<close>. Это нужно, чтобы сравнивать часы
  с номерами событий.
\<close>

lemma replay_times:
  assumes "replay P s C d w = Some (es, s', C')"
    and "i < length es"
  shows "ev_time (es ! i) = Suc (d + i)"
  using assms
proof (induct w arbitrary: s C d es s' C' i)
  case Nil
  then show ?case by simp
next
  case (Cons p ps)
  then obtain a C1 vc es' where
      rest: "replay P (exec_op p a s) C1 (Suc d) ps = Some (es', s', C')"
    and es: "es = VcEvent p a (Suc d) vc # es'"
    by (auto split: option.splits prod.splits if_splits)
  show ?case
  proof (cases i)
    case 0
    then show ?thesis using es by simp
  next
    case (Suc i')
    have "i' < length es'" using Cons.prems Suc es by simp
    then have "ev_time (es' ! i') = Suc (Suc d + i')"
      using Cons.hyps rest by blast
    then show ?thesis using es Suc by simp
  qed
qed

text \<open>
  В часах события собственная компонента процесса равна времени события.
  Это свойство входит в инварианты и используется предикатом \<open>sees\<close>.
\<close>

lemma replay_clock_pid:
  assumes "replay P s C d w = Some (es, s', C')"
    and "i < length es"
  shows "ev_vc (es ! i) (ev_pid (es ! i)) = ev_time (es ! i)"
  using assms
proof (induct w arbitrary: s C d es s' C' i)
  case Nil
  then show ?case by simp
next
  case (Cons p ps)
  then obtain a C1 vc es' where
      stepc: "clock_step p a (Suc d) C = (C1, vc)"
    and rest: "replay P (exec_op p a s) C1 (Suc d) ps = Some (es', s', C')"
    and es: "es = VcEvent p a (Suc d) vc # es'"
    by (auto split: option.splits prod.splits if_splits)
  show ?case
  proof (cases i)
    case 0
    have "i = 0" using 0 by simp
    have "snd (clock_step p a (Suc d) C) p = Suc d" by (rule clock_step_time)
    then show ?thesis using es stepc \<open>i = 0\<close> by simp
  next
    case (Suc i')
    have "i' < length es'" using Cons.prems Suc es by simp
    then show ?thesis using Cons.hyps rest es Suc by simp
  qed
qed

section \<open>Happens-before и наблюдение по часам\<close>

text \<open>
  Отношение happens-before на индексах событий. Правило \<open>hb_po\<close> связывает
  более раннее и более позднее события одного процесса. Правило \<open>hb_cf\<close>
  связывает конфликтующие события разных процессов в порядке исполнения.
  Правило \<open>hb_tr\<close> замыкает отношение по транзитивности. Это семантический
  порядок, который часы должны распознавать.
\<close>

inductive hb :: "vc_event list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool" for es where
  hb_po:
    "\<lbrakk> i < j; j < length es; ev_pid (es ! i) = ev_pid (es ! j) \<rbrakk> \<Longrightarrow> hb es i j"
| hb_cf:
    "\<lbrakk> i < j; j < length es;
       ev_pid (es ! i) \<noteq> ev_pid (es ! j);
       conflict (ev_op (es ! i)) (ev_op (es ! j)) \<rbrakk>
     \<Longrightarrow> hb es i j"
| hb_tr: "\<lbrakk> hb es i j; hb es j k \<rbrakk> \<Longrightarrow> hb es i k"

text \<open>
  Если \<open>i\<close> happens-before \<open>j\<close>, то \<open>i\<close> строго меньше \<open>j\<close> и \<open>j\<close> лежит внутри
  списка событий. Порядок согласован с порядком исполнения.
\<close>

lemma hb_bounds:
  "hb es i j \<Longrightarrow> i < j \<and> j < length es"
  by (induct rule: hb.induct) auto

text \<open>
  Happens-before иррефлексивно: событие не предшествует самому себе.
  Это следует из строгих границ индексов.
\<close>

lemma hb_irrefl: "\<not> hb es i i"
  using hb_bounds by auto

text \<open>
  Событие \<open>j\<close> видит событие \<open>i\<close>, если \<open>i\<close> раньше \<open>j\<close> и компонента часов
  события \<open>j\<close> для процесса события \<open>i\<close> не меньше времени события \<open>i\<close>.
  Так проверщик читает happens-before по векторным часам.
\<close>

definition sees :: "vc_event list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool" where
  "sees es j i \<longleftrightarrow>
     i < j \<and> j < length es \<and>
     ev_vc (es ! j) (ev_pid (es ! i)) \<ge> ev_time (es ! i)"

text \<open>
  Если \<open>j\<close> видит \<open>i\<close>, то \<open>i\<close> строго меньше \<open>j\<close> и \<open>j\<close> лежит внутри списка.
  Это те же границы, что у happens-before.
\<close>

lemma sees_bounds:
  "sees es j i \<Longrightarrow> i < j \<and> j < length es"
  by (simp add: sees_def)

text \<open>
  The last event of a process, if any, and the last write / last reads
  of a resource, reconstructed from a concrete annotated execution.
\<close>

section \<open>Последние события исполнения\<close>

text \<open>
  Индекс последнего события процесса \<open>p\<close>, если такое событие есть.
  По нему инвариант восстанавливает текущие часы процесса.
\<close>

definition last_index :: "vc_event list \<Rightarrow> pid \<Rightarrow> nat option" where
  "last_index es p =
     (if \<exists>i < length es. ev_pid (es ! i) = p
      then Some (Max {i. i < length es \<and> ev_pid (es ! i) = p})
      else None)"

text \<open>
  Индекс последней записи ресурса \<open>r\<close>, если такая запись есть.
  По нему инвариант восстанавливает часы записи ресурса.
\<close>

definition last_write_index :: "vc_event list \<Rightarrow> resource \<Rightarrow> nat option" where
  "last_write_index es r =
     (if \<exists>i < length es. resource_of (ev_op (es ! i)) = r \<and> is_write (ev_op (es ! i))
      then Some (Max {i. i < length es \<and>
                          resource_of (ev_op (es ! i)) = r \<and>
                          is_write (ev_op (es ! i))})
      else None)"

text \<open>
  Событие \<open>i\<close> — чтение эпохи ресурса \<open>r\<close>, если это чтение \<open>r\<close> и оно
  произошло после последней записи \<open>r\<close>, либо записи ещё не было.
  Именно эти чтения хранятся в часах чтения ресурса.
\<close>

definition epoch_read :: "vc_event list \<Rightarrow> resource \<Rightarrow> nat \<Rightarrow> bool" where
  "epoch_read es r i \<longleftrightarrow>
     i < length es \<and>
     resource_of (ev_op (es ! i)) = r \<and>
     \<not> is_write (ev_op (es ! i)) \<and>
     (\<forall>j. last_write_index es r = Some j \<longrightarrow> j < i)"

text \<open>
  Часы чтения ресурса: покомпонентный максимум часов всех чтений текущей
  эпохи. Если таких чтений нет, часы нулевые. Запись сливается с этим
  вектором, чтобы увидеть читателей.
\<close>

definition last_read_clock :: "vc_event list \<Rightarrow> resource \<Rightarrow> vclock" where
  "last_read_clock es r =
     (\<lambda>q. if \<exists>i. epoch_read es r i
           then Max {ev_vc (es ! i) q | i. epoch_read es r i}
           else 0)"

text \<open>
  Последнее время чтения ресурса \<open>r\<close> процессом \<open>p\<close> в текущей эпохе, либо
  ноль, если такого чтения нет. Определение и следующие леммы описывают
  это время отдельно от полного вектора \<open>last_read_clock\<close>. Дальше в
  развитии модели используется \<open>last_read_clock\<close>, а не \<open>last_read_time\<close>.
\<close>

definition last_read_time :: "vc_event list \<Rightarrow> resource \<Rightarrow> pid \<Rightarrow> nat" where
  "last_read_time es r p =
     (if \<exists>i < length es.
           resource_of (ev_op (es ! i)) = r \<and>
           \<not> is_write (ev_op (es ! i)) \<and>
           ev_pid (es ! i) = p \<and>
           (\<forall>j. last_write_index es r = Some j \<longrightarrow> j < i)
      then Max {ev_time (es ! i) | i.
                  i < length es \<and>
                  resource_of (ev_op (es ! i)) = r \<and>
                  \<not> is_write (ev_op (es ! i)) \<and>
                  ev_pid (es ! i) = p \<and>
                  (\<forall>j. last_write_index es r = Some j \<longrightarrow> j < i)}
      else 0)"

section \<open>Инварианты состояния часов\<close>

text \<open>
  Полный инвариант часов. Часы процесса совпадают с часами его последнего
  события либо нулевые. Часы записи ресурса совпадают с часами последней
  записи либо нулевые. Часы чтения равны \<open>last_read_clock\<close>. Собственная
  компонента часов события равна его времени, а время равно индексу плюс
  один. Для любой пары событий наблюдение \<open>sees\<close> совпадает с \<open>hb\<close>.
  Happens-before влечёт порядок часов. Каждая компонента не больше времени
  события. Этот инвариант — цель доказательства корректности часов.
\<close>

definition clock_inv :: "vc_event list \<Rightarrow> clock_state \<Rightarrow> bool" where
  "clock_inv es C \<longleftrightarrow>
     (\<forall>p. case last_index es p of
            None \<Rightarrow> cs_proc C p = vc_zero
          | Some i \<Rightarrow> cs_proc C p = ev_vc (es ! i)) \<and>
     (\<forall>r. r \<noteq> RLocal \<longrightarrow>
        (case last_write_index es r of
           None \<Rightarrow> cs_write C r = vc_zero
         | Some i \<Rightarrow> cs_write C r = ev_vc (es ! i))) \<and>
     (\<forall>r. r \<noteq> RLocal \<longrightarrow> cs_read C r = last_read_clock es r) \<and>
     (\<forall>i < length es. ev_vc (es ! i) (ev_pid (es ! i)) = ev_time (es ! i)) \<and>
     (\<forall>i j. i < length es \<longrightarrow> j < length es \<longrightarrow> i < j \<longrightarrow>
        (sees es j i \<longleftrightarrow> hb es i j)) \<and>
     (\<forall>i < length es. ev_time (es ! i) = Suc i) \<and>
     (\<forall>i j. hb es i j \<longrightarrow> vc_le (ev_vc (es ! i)) (ev_vc (es ! j))) \<and>
     (\<forall>i < length es. \<forall>q. ev_vc (es ! i) q \<le> ev_time (es ! i))"

text \<open>
  The structural fragment of \<open>clock_inv\<close>: clocks stored in the state match
  the annotated execution, times are execution indices, and every component
  is bounded by the event time. The semantic conjuncts \<open>sees \<longleftrightarrow> hb\<close> and
  monotonicity are restored after each step once the read clock stores
  full reader clocks.
\<close>

text \<open>
  Структурная часть инварианта: часы состояния совпадают с исполнением,
  времена равны индексам, собственные компоненты равны временам, и все
  компоненты ограничены временем события. Совпадение \<open>sees\<close> с \<open>hb\<close> и
  монотонность сюда не входят: их восстанавливают после шага отдельно.
\<close>

definition clock_struct :: "vc_event list \<Rightarrow> clock_state \<Rightarrow> bool" where
  "clock_struct es C \<longleftrightarrow>
     (\<forall>p. case last_index es p of
            None \<Rightarrow> cs_proc C p = vc_zero
          | Some i \<Rightarrow> cs_proc C p = ev_vc (es ! i)) \<and>
     (\<forall>r. r \<noteq> RLocal \<longrightarrow>
        (case last_write_index es r of
           None \<Rightarrow> cs_write C r = vc_zero
         | Some i \<Rightarrow> cs_write C r = ev_vc (es ! i))) \<and>
     (\<forall>r. r \<noteq> RLocal \<longrightarrow> cs_read C r = last_read_clock es r) \<and>
     (\<forall>i < length es. ev_vc (es ! i) (ev_pid (es ! i)) = ev_time (es ! i)) \<and>
     (\<forall>i < length es. ev_time (es ! i) = Suc i) \<and>
     (\<forall>i < length es. \<forall>q. ev_vc (es ! i) q \<le> ev_time (es ! i))"

subsection \<open>Следствия определений последних событий\<close>

text \<open>
  Полный инвариант влечёт структурный. Поэтому структурные следствия можно
  применять и там, где уже доказан \<open>clock_inv\<close>.
\<close>

lemma clock_inv_imp_struct:
  "clock_inv es C \<Longrightarrow> clock_struct es C"
  unfolding clock_inv_def clock_struct_def by blast

text \<open>
  Последнего события процесса нет в точности тогда, когда процесс ещё не
  встречался в исполнении. Это нужно для нулевой ветви инварианта.
\<close>

lemma last_index_none_iff:
  "last_index es p = None \<longleftrightarrow> \<not> (\<exists>i < length es. ev_pid (es ! i) = p)"
  by (simp add: last_index_def)

text \<open>
  Если последний индекс процесса равен \<open>i\<close>, то \<open>i\<close> — событие этого процесса
  и никакое более позднее событие ему не принадлежит. Так извлекается
  свидетель для часов процесса.
\<close>

lemma last_index_someD:
  assumes "last_index es p = Some i"
  shows "i < length es \<and> ev_pid (es ! i) = p \<and>
         (\<forall>j < length es. ev_pid (es ! j) = p \<longrightarrow> j \<le> i)"
proof -
  have ex: "\<exists>k < length es. ev_pid (es ! k) = p"
    using assms by (auto simp: last_index_def split: if_splits)
  have i_eq: "i = Max {k. k < length es \<and> ev_pid (es ! k) = p}"
    using assms ex by (simp add: last_index_def)
  have fin: "finite {k. k < length es \<and> ev_pid (es ! k) = p}"
    by simp
  have nonempty: "{k. k < length es \<and> ev_pid (es ! k) = p} \<noteq> {}"
    using ex by auto
  have max_in: "Max {k. k < length es \<and> ev_pid (es ! k) = p}
      \<in> {k. k < length es \<and> ev_pid (es ! k) = p}"
    using fin nonempty by (rule Max_in)
  have "i \<in> {k. k < length es \<and> ev_pid (es ! k) = p}"
    using i_eq max_in by simp
  moreover have "\<forall>j < length es. ev_pid (es ! j) = p \<longrightarrow> j \<le> i"
    using i_eq fin nonempty by (auto intro: Max_ge)
  ultimately show ?thesis by auto
qed

text \<open>
  Последней записи ресурса нет в точности тогда, когда ресурс ещё не
  записывался. Это нужно для нулевой ветви часов записи.
\<close>

lemma last_write_none_iff:
  "last_write_index es r = None \<longleftrightarrow>
     \<not> (\<exists>i < length es. resource_of (ev_op (es ! i)) = r \<and> is_write (ev_op (es ! i)))"
  by (auto simp: last_write_index_def)

text \<open>
  Если последний индекс записи равен \<open>i\<close>, то \<open>i\<close> — запись этого ресурса и
  никакая более поздняя запись ему не принадлежит. Так извлекается
  свидетель для часов записи.
\<close>

lemma last_write_someD:
  assumes "last_write_index es r = Some i"
  shows "i < length es \<and>
         resource_of (ev_op (es ! i)) = r \<and>
         is_write (ev_op (es ! i)) \<and>
         (\<forall>j < length es.
            resource_of (ev_op (es ! j)) = r \<and> is_write (ev_op (es ! j)) \<longrightarrow> j \<le> i)"
proof -
  let ?S = "{k. k < length es \<and>
                resource_of (ev_op (es ! k)) = r \<and>
                is_write (ev_op (es ! k))}"
  have ex: "\<exists>k. k \<in> ?S"
    using assms by (auto simp: last_write_index_def split: if_splits)
  have i_eq: "i = Max ?S"
    using assms ex by (simp add: last_write_index_def)
  have fin: "finite ?S" by simp
  have nonempty: "?S \<noteq> {}" using ex by auto
  have max_in: "Max ?S \<in> ?S" using fin nonempty by (rule Max_in)
  have "i \<in> ?S" using i_eq max_in by simp
  moreover have "\<forall>j. j \<in> ?S \<longrightarrow> j \<le> i"
    using i_eq fin ex by (auto intro: Max_ge)
  ultimately show ?thesis by auto
qed

text \<open>В пустом исполнении нет чтений эпохи. Это база для начальных часов чтения.\<close>
lemma epoch_read_empty: "\<not> epoch_read [] r i"
  by (simp add: epoch_read_def)

text \<open>В пустом исполнении часы чтения любого ресурса нулевые.\<close>
lemma last_read_clock_empty: "last_read_clock [] r = vc_zero"
  by (simp add: last_read_clock_def epoch_read_empty vc_zero_def)

text \<open>
  Пустое исполнение и начальные часы удовлетворяют полному инварианту.
  Это база индукции по повтору.
\<close>

lemma clock_inv_empty: "clock_inv [] clock0"
  by (auto simp: clock_inv_def clock0_def last_index_def last_write_index_def
        last_read_clock_empty sees_def vc_zero_def dest: hb_bounds)

text \<open>
  Множество индексов чтений эпохи конечно, потому что оно лежит среди
  индексов исполнения. Конечность нужна, чтобы брать максимум часов.
\<close>

lemma epoch_reads_finite: "finite {i. epoch_read es r i}"
proof -
  have "{i. epoch_read es r i} \<subseteq> {i. i < length es}"
    by (auto simp: epoch_read_def)
  then show ?thesis by (rule finite_subset) simp
qed

text \<open>Если чтений эпохи нет, каждая компонента часов чтения равна нулю.\<close>
lemma last_read_clock_none:
  "\<not> (\<exists>i. epoch_read es r i) \<Longrightarrow> last_read_clock es r q = 0"
  by (simp add: last_read_clock_def)

text \<open>
  Часы любого чтения эпохи не превосходят часы чтения ресурса. Запись,
  сливаясь с этими часами, видит каждое такое чтение.
\<close>

lemma last_read_clock_ge:
  assumes "epoch_read es r i"
  shows "ev_vc (es ! i) q \<le> last_read_clock es r q"
proof -
  let ?S = "{ev_vc (es ! k) q | k. epoch_read es r k}"
  have ex: "\<exists>k. epoch_read es r k" using assms by blast
  have fin: "finite ?S"
  proof -
    have "?S = (\<lambda>k. ev_vc (es ! k) q) ` {k. epoch_read es r k}"
      by auto
    then show ?thesis using epoch_reads_finite by simp
  qed
  have inS: "ev_vc (es ! i) q \<in> ?S" using assms by auto
  have "last_read_clock es r q = Max ?S"
    unfolding last_read_clock_def using ex by (simp only: if_True)
  then show ?thesis using fin inS by (simp add: Max_ge)
qed

text \<open>
  Если компонента часов чтения положительна, есть чтение эпохи, на котором
  эта компонента достигает максимума. Свидетель нужен, чтобы проследить
  происхождение ненулевой компоненты.
\<close>

lemma last_read_clock_witness:
  assumes pos: "last_read_clock es r q > 0"
  shows "\<exists>i. epoch_read es r i \<and> ev_vc (es ! i) q = last_read_clock es r q"
proof -
  have ex: "\<exists>i. epoch_read es r i"
  proof (rule ccontr)
    assume "\<not> ?thesis"
    then have "last_read_clock es r q = 0" by (rule last_read_clock_none)
    then show False using pos by simp
  qed
  let ?S = "{ev_vc (es ! k) q | k. epoch_read es r k}"
  have fin: "finite ?S"
  proof -
    have "?S = (\<lambda>k. ev_vc (es ! k) q) ` {k. epoch_read es r k}"
      by auto
    then show ?thesis using epoch_reads_finite by simp
  qed
  have nonempty: "?S \<noteq> {}" using ex by auto
  have "Max ?S \<in> ?S" using fin nonempty by (rule Max_in)
  moreover have "last_read_clock es r q = Max ?S"
    unfolding last_read_clock_def using ex by (simp only: if_True)
  ultimately show ?thesis by auto
qed

section \<open>Добавление события к исполнению\<close>

text \<open>
  Happens-before между двумя старыми событиями в расширенном исполнении
  остаётся happens-before в исходном исполнении. Новое событие не создаёт
  новых связей среди прошлых индексов.
\<close>

lemma hb_snoc_old_gen:
  assumes "hb xs i j"
    and "xs = es @ [e]"
    and "i < length es"
    and "j < length es"
  shows "hb es i j"
  using assms
proof (induct arbitrary: es e rule: hb.induct)
  case (hb_po i j)
  then have "i < length es" by simp
  then show ?case using hb_po by (auto simp: nth_append intro: hb.hb_po)
next
  case (hb_cf i j)
  then have "i < length es" by simp
  then show ?case using hb_cf by (auto simp: nth_append intro: hb.hb_cf)
next
  case (hb_tr i k j)
  have "k < length es"
  proof -
    have "i < k" and "k < j" using hb_tr.hyps hb_bounds by auto
    then show ?thesis using hb_tr.prems by simp
  qed
  then have "hb es i k" using hb_tr by blast
  moreover have "hb es k j" using hb_tr \<open>k < length es\<close> by blast
  ultimately show ?case by (rule hb.hb_tr)
qed

text \<open>Частный случай \<open>hb_snoc_old_gen\<close> для исполнения вида \<open>es @ [e]\<close>.\<close>
lemma hb_snoc_old:
  "hb (es @ [e]) i j \<Longrightarrow> i < length es \<Longrightarrow> j < length es \<Longrightarrow> hb es i j"
  by (rule hb_snoc_old_gen) simp_all

text \<open>
  Если старое событие happens-before нового последнего события, то либо
  они одного процесса, либо конфликтуют, либо есть промежуточное старое
  событие, которое уже связано с новым прямым правилом. Так раскладывается
  транзитивная связь с новым событием.
\<close>

lemma hb_snoc_into_last_gen:
  assumes "hb xs i n"
    and "xs = es @ [e]"
    and "n = length es"
    and "i < length es"
  shows "ev_pid (es ! i) = ev_pid e \<or>
         conflict (ev_op (es ! i)) (ev_op e) \<or>
         (\<exists>j < length es. hb es i j \<and>
            (ev_pid (es ! j) = ev_pid e \<or> conflict (ev_op (es ! j)) (ev_op e)))"
  using assms
proof (induct arbitrary: es e rule: hb.induct)
  case (hb_po i j)
  then have "(es @ [e]) ! i = es ! i" by (simp add: nth_append)
  then show ?case using hb_po by simp
next
  case (hb_cf i j)
  then have "(es @ [e]) ! i = es ! i" by (simp add: nth_append)
  then show ?case using hb_cf by simp
next
  case (hb_tr i k j)
  have k_old: "k < length es"
  proof -
    have "i < k" and "k < j" using hb_tr.hyps hb_bounds by auto
    then show ?thesis using hb_tr.prems by simp
  qed
  have "hb es i k" using hb_tr k_old by (blast intro: hb_snoc_old)
  have "ev_pid (es ! k) = ev_pid e \<or>
         conflict (ev_op (es ! k)) (ev_op e) \<or>
         (\<exists>j' < length es. hb es k j' \<and>
            (ev_pid (es ! j') = ev_pid e \<or> conflict (ev_op (es ! j')) (ev_op e)))"
    using hb_tr.hyps k_old hb_tr.prems by blast
  then show ?case
  proof (elim disjE)
    assume "ev_pid (es ! k) = ev_pid e"
    then show ?thesis using \<open>hb es i k\<close> k_old by blast
  next
    assume "conflict (ev_op (es ! k)) (ev_op e)"
    then show ?thesis using \<open>hb es i k\<close> k_old by blast
  next
    assume "\<exists>j' < length es. hb es k j' \<and>
              (ev_pid (es ! j') = ev_pid e \<or> conflict (ev_op (es ! j')) (ev_op e))"
    then obtain j' where "j' < length es" "hb es k j'"
      "ev_pid (es ! j') = ev_pid e \<or> conflict (ev_op (es ! j')) (ev_op e)"
      by blast
    then have "hb es i j'" using \<open>hb es i k\<close> by (blast intro: hb.hb_tr)
    then show ?thesis using \<open>j' < length es\<close>
      \<open>ev_pid (es ! j') = ev_pid e \<or> conflict (ev_op (es ! j')) (ev_op e)\<close>
      by blast
  qed
qed

text \<open>Частный случай \<open>hb_snoc_into_last_gen\<close> для последнего индекса \<open>length es\<close>.\<close>
lemma hb_snoc_into_last:
  "hb (es @ [e]) i (length es) \<Longrightarrow> i < length es \<Longrightarrow>
     ev_pid (es ! i) = ev_pid e \<or>
     conflict (ev_op (es ! i)) (ev_op e) \<or>
     (\<exists>j < length es. hb es i j \<and>
        (ev_pid (es ! j) = ev_pid e \<or> conflict (ev_op (es ! j)) (ev_op e)))"
  by (rule hb_snoc_into_last_gen) simp_all

text \<open>
  Старый индекс в расширенном списке указывает на то же событие.
  Это техническая рамка для переноса свойств на \<open>es @ [e]\<close>.
\<close>

lemma nth_append_old:
  "i < length es \<Longrightarrow> (es @ [e]) ! i = es ! i"
  by (simp add: nth_append)

text \<open>
  Для двух старых индексов happens-before в расширенном исполнении
  совпадает с happens-before в исходном. Добавление события не меняет
  порядок среди прошлых событий.
\<close>

lemma hb_snoc_same:
  assumes i: "i < length es"
    and j: "j < length es"
  shows "hb (es @ [e]) i j \<longleftrightarrow> hb es i j"
proof
  assume "hb (es @ [e]) i j"
  then show "hb es i j" using i j by (rule hb_snoc_old)
next
  assume "hb es i j"
  then show "hb (es @ [e]) i j"
  proof (induct rule: hb.induct)
    case (hb_po i j)
    then have "i < length es" "j < length es" using hb_bounds by auto
    then show ?case using hb_po by (auto simp: nth_append intro: hb.hb_po)
  next
    case (hb_cf i j)
    then have "i < length es" "j < length es" using hb_bounds by auto
    then show ?case using hb_cf by (auto simp: nth_append intro: hb.hb_cf)
  next
    case (hb_tr i j k)
    then show ?case by (blast intro: hb.hb_tr)
  qed
qed

text \<open>
  Для двух старых индексов предикат \<open>sees\<close> в расширенном исполнении
  совпадает с \<open>sees\<close> в исходном: часы старых событий не меняются.
\<close>

lemma sees_snoc_old:
  assumes i: "i < length es" and j: "j < length es"
  shows "sees (es @ [e]) j i \<longleftrightarrow> sees es j i"
  using i j by (simp add: sees_def nth_append)

section \<open>Проекции шага часов\<close>

text \<open>
  Часы события после шага равны тику результата слияния. Для локальной
  операции сливать нечего. Для чтения сливаются часы процесса и последней
  записи. Для записи добавляются часы чтений эпохи. Лемма даёт явную
  формулу часов нового события.
\<close>

lemma clock_step_vc:
  assumes "clock_step p a t C = (C', vc)"
  shows "vc = vc_tick p t
           (if resource_of a = RLocal then cs_proc C p
            else if is_write a
            then vc_merge (vc_merge (cs_proc C p) (cs_write C (resource_of a)))
                   (cs_read C (resource_of a))
            else vc_merge (cs_proc C p) (cs_write C (resource_of a)))"
proof (cases "resource_of a = RLocal")
  case True
  then show ?thesis using assms by (simp add: clock_step_def Let_def prod.inject)
next
  case False
  then show ?thesis
  proof (cases "is_write a")
    case True
    then show ?thesis using assms False by (simp add: clock_step_def Let_def prod.inject)
  next
    case False
    then show ?thesis using assms \<open>resource_of a \<noteq> RLocal\<close>
      by (simp add: clock_step_def Let_def prod.inject)
  qed
qed

text \<open>Следующие леммы описывают, как шаг часов обновляет поля состояния. Они нужны как рамки при доказательстве сохранения инварианта.\<close>

text \<open>Часы процессов обновляются только у исполнившего шаг процесса.\<close>
lemma clock_step_proc:
  assumes "clock_step p a t C = (C', vc)"
  shows "cs_proc C' = (cs_proc C)(p := vc)"
proof -
  have "C' = fst (clock_step p a t C)" using assms by simp
  then show ?thesis using assms by (simp add: clock_step_def Let_def)
qed

text \<open>Часы записи меняются только у ресурса нелокальной записи.\<close>
lemma clock_step_write:
  assumes "clock_step p a t C = (C', vc)"
  shows "cs_write C' =
           (if resource_of a \<noteq> RLocal \<and> is_write a
            then (cs_write C)(resource_of a := vc) else cs_write C)"
proof -
  have "C' = fst (clock_step p a t C)" using assms by simp
  moreover have "vc = snd (clock_step p a t C)" using assms by simp
  ultimately show ?thesis using assms by (simp add: clock_step_def Let_def)
qed

text \<open>Часы чтения обнуляются записью и сливаются чтением того же ресурса.\<close>
lemma clock_step_read:
  assumes step: "clock_step p a t C = (C', vc)"
  shows "cs_read C' =
           (if resource_of a = RLocal then cs_read C
            else if is_write a then (cs_read C)(resource_of a := vc_zero)
            else (cs_read C)(resource_of a := vc_merge (cs_read C (resource_of a)) vc))"
proof -
  have c_eq: "C' = fst (clock_step p a t C)" using step by simp
  have vc_eq: "vc = snd (clock_step p a t C)" using step by simp
  have raw: "cs_read (fst (clock_step p a t C)) =
      (if resource_of a = RLocal then cs_read C
       else if is_write a then (cs_read C)(resource_of a := vc_zero)
       else (cs_read C)(resource_of a :=
              vc_merge (cs_read C (resource_of a)) (snd (clock_step p a t C))))"
    by (simp add: clock_step_def Let_def)
  show ?thesis using c_eq vc_eq raw by simp
qed

text \<open>
  Тик процесса \<open>p\<close> не меняет компоненту другого процесса. Поэтому чужие
  компоненты нового события равны результату слияния до тика.
\<close>

lemma vc_tick_other:
  "q \<noteq> p \<Longrightarrow> vc_tick p t vc q = vc q"
  by (simp add: vc_tick_def)

text \<open>
  Каждая компонента слияния не меньше соответствующей компоненты любого
  из аргументов. Так шаг наследует сведения из часов процесса, записи и чтения.
\<close>

lemma vc_merge_ge:
  "vc_merge u v q \<ge> u q" "vc_merge u v q \<ge> v q"
  by (simp_all add: vc_merge_def)

text \<open>
  Повтор конкатенации списков равен повтору префикса, а затем суффикса
  из достигнутого состояния, с индексом, сдвинутым на длину префикса.
  События склеиваются. Это нужно, чтобы разбирать повтор по последнему шагу.
\<close>

lemma replay_append:
  "replay P s C d (u @ v) =
     (case replay P s C d u of
        None \<Rightarrow> None
      | Some (es, s1, C1) \<Rightarrow>
          (case replay P s1 C1 (d + length u) v of
             None \<Rightarrow> None
           | Some (es', s2, C2) \<Rightarrow> Some (es @ es', s2, C2)))"
  by (induct u arbitrary: s C d) (auto split: option.splits prod.splits if_splits)

section \<open>Обновление последних событий\<close>

text \<open>
  После добавления события последний индекс его процесса становится новым
  индексом, а для остальных процессов не меняется.
\<close>

lemma last_index_snoc:
  "last_index (es @ [e]) p =
     (if ev_pid e = p then Some (length es) else last_index es p)"
proof (cases "ev_pid e = p")
  case True
  have "\<exists>i < length (es @ [e]). ev_pid ((es @ [e]) ! i) = p"
    using True by (rule_tac x = "length es" in exI) simp
  moreover have "{i. i < length (es @ [e]) \<and> ev_pid ((es @ [e]) ! i) = p} =
                  insert (length es) {i. i < length es \<and> ev_pid (es ! i) = p}"
    using True by (auto simp: nth_append less_Suc_eq)
  moreover have "Max (insert (length es) {i. i < length es \<and> ev_pid (es ! i) = p}) = length es"
    by (rule Max_eqI) auto
  ultimately show ?thesis using True by (simp add: last_index_def)
next
  case False
  have "{i. i < length (es @ [e]) \<and> ev_pid ((es @ [e]) ! i) = p} =
        {i. i < length es \<and> ev_pid (es ! i) = p}"
    using False by (auto simp: nth_append less_Suc_eq)
  then show ?thesis using False by (auto simp: last_index_def)
qed

text \<open>
  После записи ресурса последний индекс записи становится новым индексом.
  Иначе последний индекс записи не меняется.
\<close>

lemma last_write_snoc:
  "last_write_index (es @ [e]) r =
     (if resource_of (ev_op e) = r \<and> is_write (ev_op e)
      then Some (length es) else last_write_index es r)"
proof (cases "resource_of (ev_op e) = r \<and> is_write (ev_op e)")
  case True
  have "{i. i < length (es @ [e]) \<and>
            resource_of (ev_op ((es @ [e]) ! i)) = r \<and>
            is_write (ev_op ((es @ [e]) ! i))} =
        insert (length es)
          {i. i < length es \<and>
              resource_of (ev_op (es ! i)) = r \<and>
              is_write (ev_op (es ! i))}"
    using True by (auto simp: nth_append less_Suc_eq)
  moreover have "\<exists>i < length (es @ [e]).
        resource_of (ev_op ((es @ [e]) ! i)) = r \<and> is_write (ev_op ((es @ [e]) ! i))"
    using True by (rule_tac x = "length es" in exI) simp
  moreover have "Max (insert (length es)
          {i. i < length es \<and>
              resource_of (ev_op (es ! i)) = r \<and>
              is_write (ev_op (es ! i))}) = length es"
    by (rule Max_eqI) auto
  ultimately show ?thesis using True by (simp add: last_write_index_def)
next
  case False
  have "{i. i < length (es @ [e]) \<and>
            resource_of (ev_op ((es @ [e]) ! i)) = r \<and>
            is_write (ev_op ((es @ [e]) ! i))} =
        {i. i < length es \<and>
            resource_of (ev_op (es ! i)) = r \<and>
            is_write (ev_op (es ! i))}"
    using False by (auto simp: nth_append less_Suc_eq)
  then show ?thesis using False by (auto simp: last_write_index_def)
qed

text \<open>Следующие леммы описывают изменение \<open>last_read_time\<close> при добавлении события. В дальнейших теориях они не используются: часы чтений ведутся через \<open>last_read_clock\<close>.\<close>

text \<open>После записи ресурса последние времена чтений эпохи обнуляются.\<close>
lemma last_read_time_snoc_write:
  assumes wr: "resource_of (ev_op e) = r \<and> is_write (ev_op e)"
  shows "last_read_time (es @ [e]) r p = 0"
proof -
  have lw: "last_write_index (es @ [e]) r = Some (length es)"
    using wr by (simp add: last_write_snoc)
  have "\<not> (\<exists>i < length (es @ [e]).
            resource_of (ev_op ((es @ [e]) ! i)) = r \<and>
            \<not> is_write (ev_op ((es @ [e]) ! i)) \<and>
            ev_pid ((es @ [e]) ! i) = p \<and>
            (\<forall>j. last_write_index (es @ [e]) r = Some j \<longrightarrow> j < i))"
  proof
    assume "\<exists>i < length (es @ [e]).
              resource_of (ev_op ((es @ [e]) ! i)) = r \<and>
              \<not> is_write (ev_op ((es @ [e]) ! i)) \<and>
              ev_pid ((es @ [e]) ! i) = p \<and>
              (\<forall>j. last_write_index (es @ [e]) r = Some j \<longrightarrow> j < i)"
    then obtain i where i: "i < length (es @ [e])"
      and rd: "\<not> is_write (ev_op ((es @ [e]) ! i))"
      and after: "\<forall>j. last_write_index (es @ [e]) r = Some j \<longrightarrow> j < i"
      by blast
    have "i > length es" using after lw by simp
    then show False using i by simp
  qed
  then have nex:
    "\<not> (\<exists>i<length (es @ [e]).
          resource_of (ev_op ((es @ [e]) ! i)) = r \<and>
          \<not> is_write (ev_op ((es @ [e]) ! i)) \<and>
          ev_pid ((es @ [e]) ! i) = p \<and>
          (\<forall>j. last_write_index (es @ [e]) r = Some j \<longrightarrow> j < i))"
    by simp
  show ?thesis
  proof (unfold last_read_time_def)
    show "(if \<exists>i<length (es @ [e]).
              resource_of (ev_op ((es @ [e]) ! i)) = r \<and>
              \<not> is_write (ev_op ((es @ [e]) ! i)) \<and>
              ev_pid ((es @ [e]) ! i) = p \<and>
              (\<forall>j. last_write_index (es @ [e]) r = Some j \<longrightarrow> j < i)
           then Max {ev_time ((es @ [e]) ! i) | i.
              i < length (es @ [e]) \<and>
              resource_of (ev_op ((es @ [e]) ! i)) = r \<and>
              \<not> is_write (ev_op ((es @ [e]) ! i)) \<and>
              ev_pid ((es @ [e]) ! i) = p \<and>
              (\<forall>j. last_write_index (es @ [e]) r = Some j \<longrightarrow> j < i)}
           else 0) = 0"
      using nex by (simp only: if_False)
  qed
qed

text \<open>Событие, которое не есть чтение этого процесса данного ресурса, не меняет последнее время чтения.\<close>
lemma last_read_time_snoc_other:
  assumes nw: "\<not> (resource_of (ev_op e) = r \<and> is_write (ev_op e))"
    and nr: "\<not> (resource_of (ev_op e) = r \<and> \<not> is_write (ev_op e) \<and> ev_pid e = p)"
  shows "last_read_time (es @ [e]) r p = last_read_time es r p"
proof -
  have lw: "last_write_index (es @ [e]) r = last_write_index es r"
    by (simp add: last_write_snoc nw)
  have set_eq:
    "{ev_time ((es @ [e]) ! i) | i.
        i < length (es @ [e]) \<and>
        resource_of (ev_op ((es @ [e]) ! i)) = r \<and>
        \<not> is_write (ev_op ((es @ [e]) ! i)) \<and>
        ev_pid ((es @ [e]) ! i) = p \<and>
        (\<forall>j. last_write_index (es @ [e]) r = Some j \<longrightarrow> j < i)} =
     {ev_time (es ! i) | i.
        i < length es \<and>
        resource_of (ev_op (es ! i)) = r \<and>
        \<not> is_write (ev_op (es ! i)) \<and>
        ev_pid (es ! i) = p \<and>
        (\<forall>j. last_write_index es r = Some j \<longrightarrow> j < i)}"
  proof (rule set_eqI, rule iffI)
    fix t
    assume "t \<in> {ev_time ((es @ [e]) ! i) | i.
        i < length (es @ [e]) \<and>
        resource_of (ev_op ((es @ [e]) ! i)) = r \<and>
        \<not> is_write (ev_op ((es @ [e]) ! i)) \<and>
        ev_pid ((es @ [e]) ! i) = p \<and>
        (\<forall>j. last_write_index (es @ [e]) r = Some j \<longrightarrow> j < i)}"
    then obtain i where i: "i < length (es @ [e])"
      and props: "resource_of (ev_op ((es @ [e]) ! i)) = r \<and>
                  \<not> is_write (ev_op ((es @ [e]) ! i)) \<and>
                  ev_pid ((es @ [e]) ! i) = p \<and>
                  (\<forall>j. last_write_index (es @ [e]) r = Some j \<longrightarrow> j < i)"
      and t: "t = ev_time ((es @ [e]) ! i)"
      by blast
    have "i < length es"
    proof (rule ccontr)
      assume "\<not> i < length es"
      then have "i = length es" using i by simp
      then show False using props nr by simp
    qed
    then show "t \<in> {ev_time (es ! i) | i.
        i < length es \<and>
        resource_of (ev_op (es ! i)) = r \<and>
        \<not> is_write (ev_op (es ! i)) \<and>
        ev_pid (es ! i) = p \<and>
        (\<forall>j. last_write_index es r = Some j \<longrightarrow> j < i)}"
      using props t lw by (auto simp: nth_append)
  next
    fix t
    assume "t \<in> {ev_time (es ! i) | i.
        i < length es \<and>
        resource_of (ev_op (es ! i)) = r \<and>
        \<not> is_write (ev_op (es ! i)) \<and>
        ev_pid (es ! i) = p \<and>
        (\<forall>j. last_write_index es r = Some j \<longrightarrow> j < i)}"
    then obtain i where i: "i < length es"
      and props: "resource_of (ev_op (es ! i)) = r \<and>
                  \<not> is_write (ev_op (es ! i)) \<and>
                  ev_pid (es ! i) = p \<and>
                  (\<forall>j. last_write_index es r = Some j \<longrightarrow> j < i)"
      and t: "t = ev_time (es ! i)"
      by blast
    show "t \<in> {ev_time ((es @ [e]) ! i) | i.
        i < length (es @ [e]) \<and>
        resource_of (ev_op ((es @ [e]) ! i)) = r \<and>
        \<not> is_write (ev_op ((es @ [e]) ! i)) \<and>
        ev_pid ((es @ [e]) ! i) = p \<and>
        (\<forall>j. last_write_index (es @ [e]) r = Some j \<longrightarrow> j < i)}"
      using i props t lw by (auto simp: nth_append)
  qed
  have ex_eq:
    "(\<exists>i < length (es @ [e]).
        resource_of (ev_op ((es @ [e]) ! i)) = r \<and>
        \<not> is_write (ev_op ((es @ [e]) ! i)) \<and>
        ev_pid ((es @ [e]) ! i) = p \<and>
        (\<forall>j. last_write_index (es @ [e]) r = Some j \<longrightarrow> j < i)) \<longleftrightarrow>
     (\<exists>i < length es.
        resource_of (ev_op (es ! i)) = r \<and>
        \<not> is_write (ev_op (es ! i)) \<and>
        ev_pid (es ! i) = p \<and>
        (\<forall>j. last_write_index es r = Some j \<longrightarrow> j < i))"
  proof
    assume "\<exists>i < length (es @ [e]).
        resource_of (ev_op ((es @ [e]) ! i)) = r \<and>
        \<not> is_write (ev_op ((es @ [e]) ! i)) \<and>
        ev_pid ((es @ [e]) ! i) = p \<and>
        (\<forall>j. last_write_index (es @ [e]) r = Some j \<longrightarrow> j < i)"
    then obtain i where i: "i < length (es @ [e])"
      and props: "resource_of (ev_op ((es @ [e]) ! i)) = r \<and>
                  \<not> is_write (ev_op ((es @ [e]) ! i)) \<and>
                  ev_pid ((es @ [e]) ! i) = p \<and>
                  (\<forall>j. last_write_index (es @ [e]) r = Some j \<longrightarrow> j < i)"
      by blast
    have "i < length es"
    proof (rule ccontr)
      assume "\<not> i < length es"
      then have "i = length es" using i by simp
      then show False using props nr by simp
    qed
    then show "\<exists>i < length es.
        resource_of (ev_op (es ! i)) = r \<and>
        \<not> is_write (ev_op (es ! i)) \<and>
        ev_pid (es ! i) = p \<and>
        (\<forall>j. last_write_index es r = Some j \<longrightarrow> j < i)"
      using props lw by (auto simp: nth_append)
  next
    assume "\<exists>i < length es.
        resource_of (ev_op (es ! i)) = r \<and>
        \<not> is_write (ev_op (es ! i)) \<and>
        ev_pid (es ! i) = p \<and>
        (\<forall>j. last_write_index es r = Some j \<longrightarrow> j < i)"
    then show "\<exists>i < length (es @ [e]).
        resource_of (ev_op ((es @ [e]) ! i)) = r \<and>
        \<not> is_write (ev_op ((es @ [e]) ! i)) \<and>
        ev_pid ((es @ [e]) ! i) = p \<and>
        (\<forall>j. last_write_index (es @ [e]) r = Some j \<longrightarrow> j < i)"
      using lw by (auto simp: nth_append)
  qed
  show ?thesis
  proof (cases "\<exists>i < length es.
        resource_of (ev_op (es ! i)) = r \<and>
        \<not> is_write (ev_op (es ! i)) \<and>
        ev_pid (es ! i) = p \<and>
        (\<forall>j. last_write_index es r = Some j \<longrightarrow> j < i)")
    case True
    then have ex_new: "\<exists>i < length (es @ [e]).
        resource_of (ev_op ((es @ [e]) ! i)) = r \<and>
        \<not> is_write (ev_op ((es @ [e]) ! i)) \<and>
        ev_pid ((es @ [e]) ! i) = p \<and>
        (\<forall>j. last_write_index (es @ [e]) r = Some j \<longrightarrow> j < i)"
      using ex_eq by simp
    have max_eq:
      "Max {ev_time ((es @ [e]) ! i) | i.
          i < length (es @ [e]) \<and>
          resource_of (ev_op ((es @ [e]) ! i)) = r \<and>
          \<not> is_write (ev_op ((es @ [e]) ! i)) \<and>
          ev_pid ((es @ [e]) ! i) = p \<and>
          (\<forall>j. last_write_index (es @ [e]) r = Some j \<longrightarrow> j < i)} =
       Max {ev_time (es ! i) | i.
          i < length es \<and>
          resource_of (ev_op (es ! i)) = r \<and>
          \<not> is_write (ev_op (es ! i)) \<and>
          ev_pid (es ! i) = p \<and>
          (\<forall>j. last_write_index es r = Some j \<longrightarrow> j < i)}"
      using set_eq by simp
    show ?thesis
      unfolding last_read_time_def
      using True ex_new max_eq by simp
  next
    case False
    then have nex_new: "\<not> (\<exists>i < length (es @ [e]).
        resource_of (ev_op ((es @ [e]) ! i)) = r \<and>
        \<not> is_write (ev_op ((es @ [e]) ! i)) \<and>
        ev_pid ((es @ [e]) ! i) = p \<and>
        (\<forall>j. last_write_index (es @ [e]) r = Some j \<longrightarrow> j < i))"
      using ex_eq by simp
    show ?thesis
      unfolding last_read_time_def
      using False nex_new by (simp only: if_False if_True)
  qed
qed

text \<open>Новое чтение процесса становится его последним временем чтения эпохи.\<close>
lemma last_read_time_snoc_read:
  assumes rd: "resource_of (ev_op e) = r \<and> \<not> is_write (ev_op e) \<and> ev_pid e = p"
    and tm: "ev_time e = Suc (length es)"
    and old: "\<forall>i < length es. ev_time (es ! i) = Suc i"
  shows "last_read_time (es @ [e]) r p = ev_time e"
proof -
  have nw: "\<not> (resource_of (ev_op e) = r \<and> is_write (ev_op e))" using rd by simp
  have lw: "last_write_index (es @ [e]) r = last_write_index es r"
    by (simp add: last_write_snoc nw)
  let ?S = "{ev_time ((es @ [e]) ! i) | i.
        i < length (es @ [e]) \<and>
        resource_of (ev_op ((es @ [e]) ! i)) = r \<and>
        \<not> is_write (ev_op ((es @ [e]) ! i)) \<and>
        ev_pid ((es @ [e]) ! i) = p \<and>
        (\<forall>j. last_write_index (es @ [e]) r = Some j \<longrightarrow> j < i)}"
  have in_set: "ev_time e \<in> ?S"
  proof -
    have after: "\<forall>j. last_write_index (es @ [e]) r = Some j \<longrightarrow> length es > j"
    proof (intro allI impI)
      fix j
      assume "last_write_index (es @ [e]) r = Some j"
      then have "last_write_index es r = Some j" using lw by simp
      then show "length es > j" using last_write_someD by auto
    qed
    have nth: "(es @ [e]) ! length es = e" by simp
    show ?thesis
      unfolding mem_Collect_eq
      apply (rule_tac x = "length es" in exI)
      using rd after nth by simp
  qed
  have bound: "\<forall>t \<in> ?S. t \<le> ev_time e"
  proof
    fix t assume "t \<in> ?S"
    then obtain i where i: "i < length (es @ [e])" and te: "t = ev_time ((es @ [e]) ! i)"
      by blast
    show "t \<le> ev_time e"
    proof (cases "i < length es")
      case True
      then have "t = Suc i" using te old by (simp add: nth_append)
      then show ?thesis using tm True by simp
    next
      case False
      then have "i = length es" using i by simp
      then show ?thesis using te by simp
    qed
  qed
  have fin: "finite ?S" by simp
  have nonempty: "?S \<noteq> {}" using in_set by auto
  have max_eq: "Max ?S = ev_time e"
  proof (rule Max_eqI)
    show "finite ?S" by (rule fin)
    show "ev_time e \<in> ?S" by (rule in_set)
    show "\<And>y. y \<in> ?S \<Longrightarrow> y \<le> ev_time e" using bound by blast
  qed
  moreover have "\<exists>i < length (es @ [e]).
        resource_of (ev_op ((es @ [e]) ! i)) = r \<and>
        \<not> is_write (ev_op ((es @ [e]) ! i)) \<and>
        ev_pid ((es @ [e]) ! i) = p \<and>
        (\<forall>j. last_write_index (es @ [e]) r = Some j \<longrightarrow> j < i)"
    using in_set by auto
  ultimately show ?thesis using max_eq by (simp add: last_read_time_def)
qed

section \<open>Извлечение конъюнктов инвариантов\<close>

text \<open>Следующие леммы извлекают отдельные конъюнкты полного инварианта \<open>clock_inv\<close>. Они нужны в доказательствах сохранения инварианта и характеризации happens-before.\<close>

text \<open>Часы процесса в состоянии равны часам его последнего события либо нулю.\<close>
lemma clock_inv_proc:
  assumes "clock_inv es C"
  shows "cs_proc C p = (case last_index es p of None \<Rightarrow> vc_zero | Some i \<Rightarrow> ev_vc (es ! i))"
proof -
  have allp:
    "\<forall>p. case last_index es p of
           None \<Rightarrow> cs_proc C p = vc_zero
         | Some i \<Rightarrow> cs_proc C p = ev_vc (es ! i)"
    using assms unfolding clock_inv_def by (elim conjE) assumption
  have "case last_index es p of
          None \<Rightarrow> cs_proc C p = vc_zero
        | Some i \<Rightarrow> cs_proc C p = ev_vc (es ! i)"
    using allp by blast
  then show ?thesis by (simp split: option.splits)
qed

text \<open>Часы записи ресурса равны часам последней записи либо нулю.\<close>
lemma clock_inv_write:
  assumes "clock_inv es C" and "r \<noteq> RLocal"
  shows "cs_write C r = (case last_write_index es r of None \<Rightarrow> vc_zero | Some i \<Rightarrow> ev_vc (es ! i))"
proof -
  have allr:
    "\<forall>r. r \<noteq> RLocal \<longrightarrow>
       (case last_write_index es r of
          None \<Rightarrow> cs_write C r = vc_zero
        | Some i \<Rightarrow> cs_write C r = ev_vc (es ! i))"
    using assms(1) unfolding clock_inv_def by (elim conjE) assumption
  have "case last_write_index es r of
          None \<Rightarrow> cs_write C r = vc_zero
        | Some i \<Rightarrow> cs_write C r = ev_vc (es ! i)"
    using allr assms(2) by blast
  then show ?thesis by (simp split: option.splits)
qed

text \<open>Часы чтения ресурса равны \<open>last_read_clock\<close>.\<close>
lemma clock_inv_read:
  assumes "clock_inv es C" and "r \<noteq> RLocal"
  shows "cs_read C r = last_read_clock es r"
proof -
  have "\<forall>r. r \<noteq> RLocal \<longrightarrow> cs_read C r = last_read_clock es r"
    using assms(1) unfolding clock_inv_def by (elim conjE) assumption
  then show ?thesis using assms(2) by blast
qed

text \<open>Время события равно его индексу плюс один.\<close>
lemma clock_inv_time:
  assumes "clock_inv es C" and "i < length es"
  shows "ev_time (es ! i) = Suc i"
proof -
  have "\<forall>i < length es. ev_time (es ! i) = Suc i"
    using assms(1) unfolding clock_inv_def by (elim conjE) assumption
  then show ?thesis using assms(2) by blast
qed

text \<open>Собственная компонента часов события равна времени события.\<close>
lemma clock_inv_pid:
  assumes "clock_inv es C" and "i < length es"
  shows "ev_vc (es ! i) (ev_pid (es ! i)) = ev_time (es ! i)"
proof -
  have "\<forall>i < length es. ev_vc (es ! i) (ev_pid (es ! i)) = ev_time (es ! i)"
    using assms(1) unfolding clock_inv_def by (elim conjE) assumption
  then show ?thesis using assms(2) by blast
qed

text \<open>На паре событий наблюдение по часам совпадает с happens-before.\<close>
lemma clock_inv_sees:
  assumes "clock_inv es C" and "i < length es" and "j < length es" and "i < j"
  shows "sees es j i \<longleftrightarrow> hb es i j"
proof -
  have "\<forall>i j. i < length es \<longrightarrow> j < length es \<longrightarrow> i < j \<longrightarrow> (sees es j i \<longleftrightarrow> hb es i j)"
    using assms(1) unfolding clock_inv_def by (elim conjE) assumption
  then show ?thesis using assms(2-4) by blast
qed

text \<open>Happens-before влечёт порядок векторных часов событий.\<close>
lemma clock_inv_mono:
  assumes "clock_inv es C" and "hb es i j"
  shows "vc_le (ev_vc (es ! i)) (ev_vc (es ! j))"
proof -
  have "\<forall>i j. hb es i j \<longrightarrow> vc_le (ev_vc (es ! i)) (ev_vc (es ! j))"
    using assms(1) unfolding clock_inv_def by (elim conjE) assumption
  then show ?thesis using assms(2) by blast
qed

text \<open>Каждая компонента часов события не больше времени события.\<close>
lemma clock_inv_bound:
  assumes "clock_inv es C" and "i < length es"
  shows "ev_vc (es ! i) q \<le> ev_time (es ! i)"
proof -
  have "\<forall>i < length es. \<forall>q. ev_vc (es ! i) q \<le> ev_time (es ! i)"
    using assms(1) unfolding clock_inv_def by (elim conjE) assumption
  then show ?thesis using assms(2) by blast
qed

subsection \<open>Конъюнкты структурного инварианта\<close>

text \<open>Следующие леммы извлекают конъюнкты структурного инварианта \<open>clock_struct\<close>. Они нужны, пока семантические свойства ещё не восстановлены.\<close>

text \<open>Часы процесса совпадают с часами его последнего события либо нулевые.\<close>
lemma clock_struct_proc:
  assumes "clock_struct es C"
  shows "cs_proc C p = (case last_index es p of None \<Rightarrow> vc_zero | Some i \<Rightarrow> ev_vc (es ! i))"
proof -
  have allp:
    "\<forall>p. case last_index es p of
           None \<Rightarrow> cs_proc C p = vc_zero
         | Some i \<Rightarrow> cs_proc C p = ev_vc (es ! i)"
    using assms unfolding clock_struct_def by (elim conjE) assumption
  have "case last_index es p of
          None \<Rightarrow> cs_proc C p = vc_zero
        | Some i \<Rightarrow> cs_proc C p = ev_vc (es ! i)"
    using allp by blast
  then show ?thesis by (simp split: option.splits)
qed

text \<open>Часы записи ресурса совпадают с часами последней записи либо нулевые.\<close>
lemma clock_struct_write:
  assumes "clock_struct es C" and "r \<noteq> RLocal"
  shows "cs_write C r = (case last_write_index es r of None \<Rightarrow> vc_zero | Some i \<Rightarrow> ev_vc (es ! i))"
proof -
  have allr:
    "\<forall>r. r \<noteq> RLocal \<longrightarrow>
       (case last_write_index es r of
          None \<Rightarrow> cs_write C r = vc_zero
        | Some i \<Rightarrow> cs_write C r = ev_vc (es ! i))"
    using assms(1) unfolding clock_struct_def by (elim conjE) assumption
  have "case last_write_index es r of
          None \<Rightarrow> cs_write C r = vc_zero
        | Some i \<Rightarrow> cs_write C r = ev_vc (es ! i)"
    using allr assms(2) by blast
  then show ?thesis by (simp split: option.splits)
qed

text \<open>Часы чтения ресурса совпадают с \<open>last_read_clock\<close>.\<close>
lemma clock_struct_read:
  assumes "clock_struct es C" and "r \<noteq> RLocal"
  shows "cs_read C r = last_read_clock es r"
proof -
  have "\<forall>r. r \<noteq> RLocal \<longrightarrow> cs_read C r = last_read_clock es r"
    using assms(1) unfolding clock_struct_def by (elim conjE) assumption
  then show ?thesis using assms(2) by blast
qed

text \<open>Время события равно индексу плюс один.\<close>
lemma clock_struct_time:
  assumes "clock_struct es C" and "i < length es"
  shows "ev_time (es ! i) = Suc i"
proof -
  have "\<forall>i < length es. ev_time (es ! i) = Suc i"
    using assms(1) unfolding clock_struct_def by (elim conjE) assumption
  then show ?thesis using assms(2) by blast
qed

text \<open>Собственная компонента часов события равна времени события.\<close>
lemma clock_struct_pid:
  assumes "clock_struct es C" and "i < length es"
  shows "ev_vc (es ! i) (ev_pid (es ! i)) = ev_time (es ! i)"
proof -
  have "\<forall>i < length es. ev_vc (es ! i) (ev_pid (es ! i)) = ev_time (es ! i)"
    using assms(1) unfolding clock_struct_def by (elim conjE) assumption
  then show ?thesis using assms(2) by blast
qed

text \<open>Каждая компонента часов события не больше времени события.\<close>
lemma clock_struct_bound:
  assumes "clock_struct es C" and "i < length es"
  shows "ev_vc (es ! i) q \<le> ev_time (es ! i)"
proof -
  have "\<forall>i < length es. \<forall>q. ev_vc (es ! i) q \<le> ev_time (es ! i)"
    using assms(1) unfolding clock_struct_def by (elim conjE) assumption
  then show ?thesis using assms(2) by blast
qed

text \<open>
  Пустое исполнение и начальные часы удовлетворяют структурному инварианту.
  Это база индукции, где ещё не используется совпадение \<open>sees\<close> с \<open>hb\<close>.
\<close>

lemma clock_struct_empty: "clock_struct [] clock0"
  by (rule clock_inv_imp_struct[OF clock_inv_empty])

section \<open>Часы чтения после нового события\<close>

text \<open>
  Если новое событие не является записью ресурса \<open>r\<close>, последний индекс
  записи \<open>r\<close> не меняется. Это покрывает чтения и чужие операции.
\<close>

lemma last_write_snoc_read:
  assumes "\<not> is_write (ev_op e) \<or> resource_of (ev_op e) \<noteq> r"
  shows "last_write_index (es @ [e]) r = last_write_index es r"
  using assms by (auto simp: last_write_snoc)

text \<open>Следующие леммы описывают изменение эпохи чтения и часов чтения при добавлении события. Они нужны для сохранения равенства \<open>cs_read\<close> и \<open>last_read_clock\<close>.\<close>

text \<open>После записи ресурса в новой эпохе нет чтений этого ресурса.\<close>
lemma epoch_read_snoc_write:
  assumes wr: "resource_of (ev_op e) = r \<and> is_write (ev_op e)"
  shows "\<not> epoch_read (es @ [e]) r i"
proof
  assume ep: "epoch_read (es @ [e]) r i"
  have lw: "last_write_index (es @ [e]) r = Some (length es)"
    using wr by (simp add: last_write_snoc)
  have "i < length (es @ [e])" and after: "length es < i"
    using ep lw by (auto simp: epoch_read_def)
  then show False by simp
qed

text \<open>После записи ресурса часы чтения становятся нулевыми.\<close>
lemma last_read_clock_snoc_write:
  assumes wr: "resource_of (ev_op e) = r \<and> is_write (ev_op e)"
  shows "last_read_clock (es @ [e]) r = vc_zero"
proof -
  have "\<not> (\<exists>i. epoch_read (es @ [e]) r i)"
    using epoch_read_snoc_write[OF wr] by blast
  then show ?thesis by (simp add: last_read_clock_def vc_zero_def)
qed

text \<open>Событие другого ресурса не меняет множество чтений эпохи.\<close>
lemma epoch_read_snoc_other:
  assumes nr: "resource_of (ev_op e) \<noteq> r"
  shows "epoch_read (es @ [e]) r i \<longleftrightarrow> epoch_read es r i"
proof -
  have lw: "last_write_index (es @ [e]) r = last_write_index es r"
    using nr by (simp add: last_write_snoc)
  show ?thesis
  proof (cases "i < length es")
    case True
    then show ?thesis using lw nr by (auto simp: epoch_read_def nth_append)
  next
    case False
    then have "\<not> epoch_read es r i" by (simp add: epoch_read_def)
    moreover have "\<not> epoch_read (es @ [e]) r i"
    proof
      assume "epoch_read (es @ [e]) r i"
      then have "i < length (es @ [e])"
        and "resource_of (ev_op ((es @ [e]) ! i)) = r"
        by (auto simp: epoch_read_def)
      then have "i = length es" using False by simp
      then show False using nr \<open>resource_of (ev_op ((es @ [e]) ! i)) = r\<close> by simp
    qed
    ultimately show ?thesis by simp
  qed
qed

text \<open>Событие другого ресурса не меняет часы чтения.\<close>
lemma last_read_clock_snoc_other:
  assumes nr: "resource_of (ev_op e) \<noteq> r"
  shows "last_read_clock (es @ [e]) r = last_read_clock es r"
proof (rule ext)
  fix q
  have iff: "\<And>i. epoch_read (es @ [e]) r i \<longleftrightarrow> epoch_read es r i"
    by (rule epoch_read_snoc_other[OF nr])
  show "last_read_clock (es @ [e]) r q = last_read_clock es r q"
  proof (cases "\<exists>i. epoch_read es r i")
    case False
    then have "\<not> (\<exists>i. epoch_read (es @ [e]) r i)" using iff by blast
    then show ?thesis using False by (simp add: last_read_clock_def)
  next
    case True
    then have ex': "\<exists>i. epoch_read (es @ [e]) r i" using iff by blast
    have set_eq: "{ev_vc ((es @ [e]) ! i) q | i. epoch_read (es @ [e]) r i} =
                  {ev_vc (es ! i) q | i. epoch_read es r i}"
    proof -
      have old: "\<And>i. epoch_read es r i \<Longrightarrow> i < length es"
        by (simp add: epoch_read_def)
      show ?thesis
        using iff old by (auto simp: nth_append)
    qed
    show ?thesis
      unfolding last_read_clock_def using True ex' set_eq by simp
  qed
qed

text \<open>Новое чтение ресурса добавляет свой индекс к чтениям эпохи.\<close>
lemma epoch_read_snoc_read:
  assumes rd: "resource_of (ev_op e) = r \<and> \<not> is_write (ev_op e)"
  shows "epoch_read (es @ [e]) r i \<longleftrightarrow> epoch_read es r i \<or> i = length es"
proof -
  have lw: "last_write_index (es @ [e]) r = last_write_index es r"
    using rd by (simp add: last_write_snoc)
  have new: "epoch_read (es @ [e]) r (length es)"
  proof -
    have "length es < length (es @ [e])" by simp
    moreover have "resource_of (ev_op ((es @ [e]) ! length es)) = r"
      using rd by simp
    moreover have "\<not> is_write (ev_op ((es @ [e]) ! length es))"
      using rd by simp
    moreover have "\<forall>j. last_write_index (es @ [e]) r = Some j \<longrightarrow> j < length es"
    proof (intro allI impI)
      fix j assume "last_write_index (es @ [e]) r = Some j"
      then have "last_write_index es r = Some j" using lw by simp
      then show "j < length es" using last_write_someD by simp
    qed
    ultimately show ?thesis by (simp add: epoch_read_def)
  qed
  show ?thesis
  proof (cases "i < length es")
    case True
    then show ?thesis using lw rd by (auto simp: epoch_read_def nth_append)
  next
    case False
    then have "\<not> epoch_read es r i" by (simp add: epoch_read_def)
    show ?thesis
    proof (cases "i = length es")
      case True then show ?thesis using new by simp
    next
      case False
      then have "\<not> i < length (es @ [e])" using \<open>\<not> i < length es\<close> by simp
      then have "\<not> epoch_read (es @ [e]) r i" by (simp add: epoch_read_def)
      then show ?thesis using \<open>\<not> epoch_read es r i\<close> \<open>i \<noteq> length es\<close> by simp
    qed
  qed
qed

text \<open>После чтения часы чтения становятся максимумом старых часов и часов нового события.\<close>
lemma last_read_clock_snoc_read:
  assumes rd: "resource_of (ev_op e) = r \<and> \<not> is_write (ev_op e)"
  shows "last_read_clock (es @ [e]) r q = max (last_read_clock es r q) (ev_vc e q)"
proof -
  have iff: "\<And>i. epoch_read (es @ [e]) r i \<longleftrightarrow> epoch_read es r i \<or> i = length es"
    by (rule epoch_read_snoc_read[OF rd])
  have ex': "\<exists>i. epoch_read (es @ [e]) r i"
    using iff by blast
  let ?Sold = "{ev_vc (es ! i) q | i. epoch_read es r i}"
  let ?Snew = "{ev_vc ((es @ [e]) ! i) q | i. epoch_read (es @ [e]) r i}"
  have set_eq: "?Snew = insert (ev_vc e q) ?Sold"
  proof -
    have old_lt: "\<And>i. epoch_read es r i \<Longrightarrow> i < length es"
      by (simp add: epoch_read_def)
    have "\<And>i. epoch_read (es @ [e]) r i \<Longrightarrow>
            ev_vc ((es @ [e]) ! i) q = ev_vc e q \<or>
            (\<exists>k. epoch_read es r k \<and> ev_vc ((es @ [e]) ! i) q = ev_vc (es ! k) q)"
    proof -
      fix i assume ep: "epoch_read (es @ [e]) r i"
      then have "epoch_read es r i \<or> i = length es" using iff by simp
      then show "ev_vc ((es @ [e]) ! i) q = ev_vc e q \<or>
          (\<exists>k. epoch_read es r k \<and> ev_vc ((es @ [e]) ! i) q = ev_vc (es ! k) q)"
      proof
        assume "epoch_read es r i"
        then have "i < length es" by (rule old_lt)
        then show ?thesis using \<open>epoch_read es r i\<close> by (auto simp: nth_append)
      next
        assume "i = length es"
        then show ?thesis by simp
      qed
    qed
    moreover have "ev_vc e q \<in> ?Snew"
    proof -
      have "epoch_read (es @ [e]) r (length es)" using iff by blast
      moreover have "(es @ [e]) ! length es = e" by simp
      ultimately have "\<exists>i. ev_vc e q = ev_vc ((es @ [e]) ! i) q \<and>
          epoch_read (es @ [e]) r i"
        by (rule_tac x = "length es" in exI) simp
      then show ?thesis by blast
    qed
    moreover have "\<And>k. epoch_read es r k \<Longrightarrow> ev_vc (es ! k) q \<in> ?Snew"
    proof -
      fix k assume "epoch_read es r k"
      then have "epoch_read (es @ [e]) r k" using iff by simp
      moreover have "k < length es" using \<open>epoch_read es r k\<close> by (simp add: epoch_read_def)
      ultimately show "ev_vc (es ! k) q \<in> ?Snew" by (auto simp: nth_append)
    qed
    ultimately show ?thesis by auto
  qed
  have fin_old: "finite ?Sold"
  proof -
    have "?Sold = (\<lambda>i. ev_vc (es ! i) q) ` {i. epoch_read es r i}" by auto
    then show ?thesis using epoch_reads_finite by simp
  qed
  have fin_new: "finite ?Snew"
  proof -
    have "?Snew = (\<lambda>i. ev_vc ((es @ [e]) ! i) q) ` {i. epoch_read (es @ [e]) r i}" by auto
    then show ?thesis using epoch_reads_finite by simp
  qed
  have new_eq: "last_read_clock (es @ [e]) r q = Max ?Snew"
    unfolding last_read_clock_def using ex' by (simp only: if_True)
  show ?thesis
  proof (cases "\<exists>i. epoch_read es r i")
    case False
    then have "last_read_clock es r q = 0" by (simp add: last_read_clock_def)
    moreover have "?Snew = {ev_vc e q}"
      using set_eq False by auto
    moreover have "Max ?Snew = ev_vc e q" using fin_new \<open>?Snew = {ev_vc e q}\<close> by simp
    ultimately show ?thesis using new_eq by simp
  next
    case True
    have old_eq: "last_read_clock es r q = Max ?Sold"
      unfolding last_read_clock_def using True by (simp only: if_True)
    have nonempty: "?Sold \<noteq> {}" using True by auto
    have "Max ?Snew = max (Max ?Sold) (ev_vc e q)"
      using set_eq fin_old nonempty by simp
    then show ?thesis using new_eq old_eq by simp
  qed
qed

subsection \<open>Сохранение структурного инварианта шагом\<close>

text \<open>
  После шага часов поле \<open>cs_read\<close> совпадает с \<open>last_read_clock\<close> расширенного
  исполнения. Запись обнуляет эпоху, чтение сливает часы, прочие операции
  не трогают данный ресурс. Это сохраняет структурный конъюнкт чтения.
\<close>

lemma clock_read_snoc:
  assumes inv: "clock_struct es C"
    and step: "clock_step p a (Suc (length es)) C = (C', vc)"
    and e_def: "e = VcEvent p a (Suc (length es)) vc"
    and r: "r \<noteq> RLocal"
  shows "cs_read C' r = last_read_clock (es @ [e]) r"
proof (rule ext)
  fix q
  have read': "cs_read C' =
      (if resource_of a = RLocal then cs_read C
       else if is_write a then (cs_read C)(resource_of a := vc_zero)
       else (cs_read C)(resource_of a := vc_merge (cs_read C (resource_of a)) vc))"
    by (rule clock_step_read[OF step])
  have old: "cs_read C r = last_read_clock es r"
    using inv r by (rule clock_struct_read)
  show "cs_read C' r q = last_read_clock (es @ [e]) r q"
  proof (cases "resource_of a = r \<and> is_write a")
    case wr: True
    then have "cs_read C' r = vc_zero" using read' r by simp
    moreover have "last_read_clock (es @ [e]) r = vc_zero"
      using wr e_def by (simp add: last_read_clock_snoc_write)
    ultimately show ?thesis by simp
  next
    case not_wr: False
    show ?thesis
    proof (cases "resource_of a = r \<and> \<not> is_write a")
      case rd: True
      have "cs_read C' r = vc_merge (cs_read C r) vc"
        using read' rd r by simp
      moreover have "last_read_clock (es @ [e]) r q =
            max (last_read_clock es r q) (ev_vc e q)"
        using rd e_def by (simp add: last_read_clock_snoc_read)
      ultimately show ?thesis using old e_def by (simp add: vc_merge_def)
    next
      case other: False
      have same: "cs_read C' r = cs_read C r"
      proof (cases "resource_of a = RLocal")
        case True then show ?thesis using read' by simp
      next
        case nl: False
        show ?thesis
        proof (cases "is_write a")
          case True
          then have "resource_of a \<noteq> r" using not_wr by blast
          then show ?thesis using read' nl \<open>is_write a\<close> by simp
        next
          case False
          then have "resource_of a \<noteq> r" using other by blast
          then show ?thesis using read' nl \<open>\<not> is_write a\<close> by simp
        qed
      qed
      have res_ne: "resource_of (ev_op e) \<noteq> r"
      proof -
        have "resource_of a \<noteq> r"
        proof (cases "is_write a")
          case True then show ?thesis using not_wr by blast
        next
          case False then show ?thesis using other by blast
        qed
        then show ?thesis using e_def by simp
      qed
      have "last_read_clock (es @ [e]) r = last_read_clock es r"
        by (rule last_read_clock_snoc_other[OF res_ne])
      then show ?thesis using same old by simp
    qed
  qed
qed

text \<open>
  Если до шага выполнен структурный инвариант, то после добавления нового
  события выполнены все структурные конъюнкты: часы процессов, записи и
  чтения совпадают с исполнением, времена и собственные компоненты
  согласованы, и компоненты ограничены временем. Семантические свойства
  \<open>sees\<close> и монотонность здесь ещё не утверждаются.
\<close>

lemma clock_inv_struct_snoc:
  assumes inv: "clock_struct es C"
    and step: "clock_step p a (Suc (length es)) C = (C', vc)"
    and e_def: "e = VcEvent p a (Suc (length es)) vc"
  shows "(\<forall>q. case last_index (es @ [e]) q of
            None \<Rightarrow> cs_proc C' q = vc_zero
          | Some i \<Rightarrow> cs_proc C' q = ev_vc ((es @ [e]) ! i)) \<and>
         (\<forall>r. r \<noteq> RLocal \<longrightarrow>
            (case last_write_index (es @ [e]) r of
               None \<Rightarrow> cs_write C' r = vc_zero
             | Some i \<Rightarrow> cs_write C' r = ev_vc ((es @ [e]) ! i))) \<and>
         (\<forall>r. r \<noteq> RLocal \<longrightarrow> cs_read C' r = last_read_clock (es @ [e]) r) \<and>
         (\<forall>i < length (es @ [e]).
            ev_vc ((es @ [e]) ! i) (ev_pid ((es @ [e]) ! i)) =
            ev_time ((es @ [e]) ! i)) \<and>
         (\<forall>i < length (es @ [e]). ev_time ((es @ [e]) ! i) = Suc i) \<and>
         (\<forall>i < length (es @ [e]). \<forall>q.
            ev_vc ((es @ [e]) ! i) q \<le> ev_time ((es @ [e]) ! i))"
proof -
  have proc': "cs_proc C' = (cs_proc C)(p := vc)" by (rule clock_step_proc[OF step])
  have write': "cs_write C' =
      (if resource_of a \<noteq> RLocal \<and> is_write a
       then (cs_write C)(resource_of a := vc) else cs_write C)"
    by (rule clock_step_write[OF step])
  have read': "cs_read C' =
      (if resource_of a = RLocal then cs_read C
       else if is_write a then (cs_read C)(resource_of a := vc_zero)
       else (cs_read C)(resource_of a := vc_merge (cs_read C (resource_of a)) vc))"
    by (rule clock_step_read[OF step])
  have vc_p: "vc p = Suc (length es)"
  proof -
    have "snd (clock_step p a (Suc (length es)) C) p = Suc (length es)"
      by (rule clock_step_time)
    then show ?thesis using step by simp
  qed
  have proc_ok:
    "\<forall>q. case last_index (es @ [e]) q of
           None \<Rightarrow> cs_proc C' q = vc_zero
         | Some i \<Rightarrow> cs_proc C' q = ev_vc ((es @ [e]) ! i)"
  proof (intro allI)
    fix q
    show "case last_index (es @ [e]) q of
            None \<Rightarrow> cs_proc C' q = vc_zero
          | Some i \<Rightarrow> cs_proc C' q = ev_vc ((es @ [e]) ! i)"
    proof (cases "q = p")
      case True
      then have "last_index (es @ [e]) q = Some (length es)"
        by (simp add: last_index_snoc e_def)
      moreover have "(es @ [e]) ! length es = e" by simp
      ultimately show ?thesis using True proc' e_def by simp
    next
      case False
      then have li: "last_index (es @ [e]) q = last_index es q"
        by (simp add: last_index_snoc e_def)
      have cq: "cs_proc C' q = cs_proc C q" using False proc' by simp
      show ?thesis
      proof (cases "last_index es q")
        case None
        then have "cs_proc C q = vc_zero" using inv by (simp add: clock_struct_proc)
        then show ?thesis using li None cq by simp
      next
        case (Some i)
        then have i_lt: "i < length es" using last_index_someD by blast
        have "cs_proc C q = ev_vc (es ! i)" using inv Some by (simp add: clock_struct_proc)
        moreover have "(es @ [e]) ! i = es ! i" using i_lt by (simp add: nth_append)
        ultimately show ?thesis using li Some cq by simp
      qed
    qed
  qed
  have write_ok:
    "\<forall>r. r \<noteq> RLocal \<longrightarrow>
       (case last_write_index (es @ [e]) r of
          None \<Rightarrow> cs_write C' r = vc_zero
        | Some i \<Rightarrow> cs_write C' r = ev_vc ((es @ [e]) ! i))"
  proof (intro allI impI)
    fix r assume r: "r \<noteq> RLocal"
    show "case last_write_index (es @ [e]) r of
            None \<Rightarrow> cs_write C' r = vc_zero
          | Some i \<Rightarrow> cs_write C' r = ev_vc ((es @ [e]) ! i)"
    proof (cases "resource_of a = r \<and> is_write a")
      case True
      then have "last_write_index (es @ [e]) r = Some (length es)"
        by (simp add: last_write_snoc e_def)
      moreover have "(es @ [e]) ! length es = e" by simp
      moreover have "cs_write C' r = vc" using True write' r by simp
      ultimately show ?thesis using e_def by simp
    next
      case False
      have nw: "\<not> (resource_of (ev_op e) = r \<and> is_write (ev_op e))"
        using False e_def by simp
      have lw: "last_write_index (es @ [e]) r = last_write_index es r"
        by (simp add: last_write_snoc nw)
      have cw: "cs_write C' r = cs_write C r"
      proof (cases "resource_of a \<noteq> RLocal \<and> is_write a")
        case True
        then have neq: "resource_of a \<noteq> r" using False by blast
        have "cs_write C' = (cs_write C)(resource_of a := vc)"
          using write' True by simp
        then show ?thesis using neq by simp
      next
        case upd_no: False
        have "cs_write C' = cs_write C" using write' upd_no by simp
        then show ?thesis by simp
      qed
      show ?thesis
      proof (cases "last_write_index es r")
        case None
        then have "cs_write C r = vc_zero" using inv r by (simp add: clock_struct_write)
        then show ?thesis using lw None cw by simp
      next
        case (Some i)
        then have i_lt: "i < length es" using last_write_someD by blast
        have "cs_write C r = ev_vc (es ! i)" using inv r Some by (simp add: clock_struct_write)
        moreover have "(es @ [e]) ! i = es ! i" using i_lt by (simp add: nth_append)
        ultimately show ?thesis using lw Some cw by simp
      qed
    qed
  qed
  have read_ok:
    "\<forall>r. r \<noteq> RLocal \<longrightarrow> cs_read C' r = last_read_clock (es @ [e]) r"
  proof (intro allI impI)
    fix r assume r: "r \<noteq> RLocal"
    show "cs_read C' r = last_read_clock (es @ [e]) r"
      by (rule clock_read_snoc[OF inv step e_def r])
  qed
  have pid_ok:
    "\<forall>i < length (es @ [e]).
       ev_vc ((es @ [e]) ! i) (ev_pid ((es @ [e]) ! i)) =
       ev_time ((es @ [e]) ! i)"
  proof (intro allI impI)
    fix i assume i: "i < length (es @ [e])"
    show "ev_vc ((es @ [e]) ! i) (ev_pid ((es @ [e]) ! i)) =
          ev_time ((es @ [e]) ! i)"
    proof (cases "i < length es")
      case True
      then show ?thesis using inv True by (simp add: clock_struct_pid nth_append)
    next
      case False
      then have "i = length es" using i by simp
      then show ?thesis using e_def vc_p by simp
    qed
  qed
  have time_ok: "\<forall>i < length (es @ [e]). ev_time ((es @ [e]) ! i) = Suc i"
  proof (intro allI impI)
    fix i assume i: "i < length (es @ [e])"
    show "ev_time ((es @ [e]) ! i) = Suc i"
    proof (cases "i < length es")
      case True
      then show ?thesis using inv by (simp add: clock_struct_time nth_append)
    next
      case False
      then have "i = length es" using i by simp
      then show ?thesis using e_def by simp
    qed
  qed
  have vc_bound: "\<forall>q. vc q \<le> Suc (length es)"
  proof
    fix q
    show "vc q \<le> Suc (length es)"
    proof (cases "q = p")
          case True
          then show ?thesis using vc_p by simp
        next
          case False
          have pre:
            "vc q =
               (let vc0 = cs_proc C p;
                    r = resource_of a;
                    vc1 = (if r = RLocal then vc0 else vc_merge vc0 (cs_write C r))
                in if r \<noteq> RLocal \<and> is_write a then vc_merge vc1 (cs_read C r) else vc1) q"
          proof -
            have "snd (clock_step p a (Suc (length es)) C) =
                    vc_tick p (Suc (length es))
                      (let vc0 = cs_proc C p;
                           r = resource_of a;
                           vc1 = (if r = RLocal then vc0 else vc_merge vc0 (cs_write C r))
                       in if r \<noteq> RLocal \<and> is_write a then vc_merge vc1 (cs_read C r) else vc1)"
              by (rule clock_step_snd)
            then show ?thesis using step False by (simp add: vc_tick_other)
          qed
          have vc0_le: "cs_proc C p q \<le> length es"
          proof (cases "last_index es p")
            case None
            then have "cs_proc C p = vc_zero" using inv by (simp add: clock_struct_proc)
            then show ?thesis by (simp add: vc_zero_def)
          next
            case (Some k)
            then have k_lt: "k < length es" using last_index_someD by blast
            have "cs_proc C p = ev_vc (es ! k)" using inv Some by (simp add: clock_struct_proc)
            moreover have "ev_vc (es ! k) q \<le> ev_time (es ! k)"
              using inv k_lt by (rule clock_struct_bound)
            moreover have "ev_time (es ! k) = Suc k" using inv k_lt by (rule clock_struct_time)
            ultimately show ?thesis using k_lt by simp
          qed
          have wr_le: "resource_of a \<noteq> RLocal \<Longrightarrow> cs_write C (resource_of a) q \<le> length es"
          proof -
            assume r: "resource_of a \<noteq> RLocal"
            show "cs_write C (resource_of a) q \<le> length es"
            proof (cases "last_write_index es (resource_of a)")
              case None
              then have "cs_write C (resource_of a) = vc_zero"
                using inv r by (simp add: clock_struct_write)
              then show ?thesis by (simp add: vc_zero_def)
            next
              case (Some k)
              then have k_lt: "k < length es" using last_write_someD by blast
              have "cs_write C (resource_of a) = ev_vc (es ! k)"
                using inv r Some by (simp add: clock_struct_write)
              moreover have "ev_vc (es ! k) q \<le> ev_time (es ! k)"
                using inv k_lt by (rule clock_struct_bound)
              moreover have "ev_time (es ! k) = Suc k" using inv k_lt by (rule clock_struct_time)
              ultimately show ?thesis using k_lt by simp
            qed
          qed
          have rd_le: "resource_of a \<noteq> RLocal \<Longrightarrow> cs_read C (resource_of a) q \<le> length es"
          proof -
            assume r: "resource_of a \<noteq> RLocal"
            have rd_eq: "cs_read C (resource_of a) = last_read_clock es (resource_of a)"
              using inv r by (rule clock_struct_read)
            show ?thesis
            proof (cases "\<exists>k. epoch_read es (resource_of a) k")
              case False
              then have "last_read_clock es (resource_of a) q = 0"
                by (rule last_read_clock_none)
              then show ?thesis using rd_eq by simp
            next
              case True
              let ?S = "{ev_vc (es ! k) q | k. epoch_read es (resource_of a) k}"
              have fin: "finite ?S"
              proof -
                have "?S = (\<lambda>k. ev_vc (es ! k) q) ` {k. epoch_read es (resource_of a) k}"
                  by auto
                then show ?thesis using epoch_reads_finite by simp
              qed
              have nonempty: "?S \<noteq> {}" using True by auto
              have "Max ?S \<in> ?S" using fin nonempty by (rule Max_in)
              then obtain k where ep: "epoch_read es (resource_of a) k"
                and tk: "Max ?S = ev_vc (es ! k) q"
                by auto
              have k: "k < length es" using ep by (simp add: epoch_read_def)
              have "ev_vc (es ! k) q \<le> ev_time (es ! k)"
                using inv k by (rule clock_struct_bound)
              moreover have "ev_time (es ! k) = Suc k"
                using inv k by (rule clock_struct_time)
              ultimately have "ev_vc (es ! k) q \<le> length es" using k by simp
              moreover have "last_read_clock es (resource_of a) q = Max ?S"
                unfolding last_read_clock_def using True by (simp only: if_True)
              ultimately show ?thesis using rd_eq tk by simp
            qed
          qed
          have "vc q \<le> length es"
          proof (cases "resource_of a = RLocal")
            case True
            then show ?thesis using pre vc0_le by (simp add: Let_def)
          next
            case False
            then have vc_eq: "vc q = (if is_write a
                  then vc_merge (vc_merge (cs_proc C p) (cs_write C (resource_of a)))
                         (cs_read C (resource_of a)) q
                  else vc_merge (cs_proc C p) (cs_write C (resource_of a)) q)"
              using pre by (simp add: Let_def)
            show ?thesis
            proof (cases "is_write a")
              case True
              then have "vc q = max (max (cs_proc C p q) (cs_write C (resource_of a) q))
                                   (cs_read C (resource_of a) q)"
                using vc_eq by (simp add: vc_merge_def)
              then show ?thesis using vc0_le wr_le rd_le False by simp
            next
              case False2: False
              then have "vc q = max (cs_proc C p q) (cs_write C (resource_of a) q)"
                using vc_eq by (simp add: vc_merge_def)
              then show ?thesis using vc0_le wr_le \<open>resource_of a \<noteq> RLocal\<close> by simp
            qed
          qed
          then show ?thesis by simp
        qed
  qed
  have bound_ok:
    "\<forall>i < length (es @ [e]). \<forall>q.
       ev_vc ((es @ [e]) ! i) q \<le> ev_time ((es @ [e]) ! i)"
  proof (intro allI impI allI)
    fix i q assume i: "i < length (es @ [e])"
    show "ev_vc ((es @ [e]) ! i) q \<le> ev_time ((es @ [e]) ! i)"
    proof (cases "i < length es")
      case True
      have "(es @ [e]) ! i = es ! i" using True by (simp add: nth_append)
      moreover have "ev_vc (es ! i) q \<le> ev_time (es ! i)"
        using inv True by (rule clock_struct_bound)
      ultimately show ?thesis by simp
    next
      case False
      then have ie: "i = length es" using i by simp
      have "ev_vc ((es @ [e]) ! i) q = vc q" using ie e_def by simp
      moreover have "ev_time ((es @ [e]) ! i) = Suc (length es)" using ie e_def by simp
      moreover have "vc q \<le> Suc (length es)" using vc_bound by blast
      ultimately show ?thesis by simp
    qed
  qed
  show ?thesis using proc_ok write_ok read_ok pid_ok time_ok bound_ok by simp
qed

section \<open>Происхождение компонент часов\<close>

text \<open>
  Происхождение часов: каждая ненулевая компонента часов события равна
  времени некоторого события того же процесса, которое либо совпадает с
  данным событием, либо happens-before него. Так ненулевая компонента
  всегда указывает на конкретное прошлое событие.
\<close>

definition clock_origin :: "vc_event list \<Rightarrow> bool" where
  "clock_origin es \<longleftrightarrow>
     (\<forall>i < length es. \<forall>q.
        ev_vc (es ! i) q = 0 \<or>
        (\<exists>m. m < length es \<and> m \<le> i \<and>
             ev_pid (es ! m) = q \<and>
             ev_time (es ! m) = ev_vc (es ! i) q \<and>
             (m = i \<or> hb es m i)))"

text \<open>Пустое исполнение удовлетворяет инварианту происхождения: событий нет.\<close>
lemma clock_origin_empty: "clock_origin []"
  by (simp add: clock_origin_def)

text \<open>
  При полном инварианте равные времена двух событий означают равные индексы.
  Поэтому время однозначно определяет событие.
\<close>

lemma time_index_eq:
  assumes inv: "clock_inv es C"
    and i: "i < length es" and j: "j < length es"
    and eq: "ev_time (es ! i) = ev_time (es ! j)"
  shows "i = j"
proof -
  have "Suc i = Suc j"
    using inv i j eq by (simp add: clock_inv_time)
  then show ?thesis by simp
qed

text \<open>
  Две записи существования чтения эпохи отличаются только формой квантора.
  Эквивалентность нужна, чтобы раскрывать \<open>last_read_time\<close>.
\<close>

lemma last_read_ex_iff:
  "(\<exists>i. i < length es \<and>
        resource_of (ev_op (es ! i)) = r \<and>
        \<not> is_write (ev_op (es ! i)) \<and>
        ev_pid (es ! i) = p \<and>
        (\<forall>j. last_write_index es r = Some j \<longrightarrow> j < i))
   \<longleftrightarrow>
   (\<exists>i < length es.
        resource_of (ev_op (es ! i)) = r \<and>
        \<not> is_write (ev_op (es ! i)) \<and>
        ev_pid (es ! i) = p \<and>
        (\<forall>j. last_write_index es r = Some j \<longrightarrow> j < i))"
  by blast

text \<open>
  Положительное последнее время чтения достигается на конкретном чтении
  эпохи того же процесса. Свидетель нужен для разбора ненулевого времени.
\<close>

lemma last_read_time_witness:
  assumes t: "last_read_time es r p = t" and pos: "t > 0"
  shows "\<exists>i < length es.
           resource_of (ev_op (es ! i)) = r \<and>
           \<not> is_write (ev_op (es ! i)) \<and>
           ev_pid (es ! i) = p \<and>
           (\<forall>j. last_write_index es r = Some j \<longrightarrow> j < i) \<and>
           ev_time (es ! i) = t"
proof -
  let ?P = "\<lambda>i. i < length es \<and>
                resource_of (ev_op (es ! i)) = r \<and>
                \<not> is_write (ev_op (es ! i)) \<and>
                ev_pid (es ! i) = p \<and>
                (\<forall>j. last_write_index es r = Some j \<longrightarrow> j < i)"
  let ?S = "{ev_time (es ! i) | i. ?P i}"
  have ex: "\<exists>i. ?P i"
  proof (rule ccontr)
    assume nex: "\<not> (\<exists>i. ?P i)"
    have nex': "\<not> (\<exists>i < length es.
          resource_of (ev_op (es ! i)) = r \<and>
          \<not> is_write (ev_op (es ! i)) \<and>
          ev_pid (es ! i) = p \<and>
          (\<forall>j. last_write_index es r = Some j \<longrightarrow> j < i))"
      using nex last_read_ex_iff by blast
    have "last_read_time es r p = 0"
      unfolding last_read_time_def using nex' by (simp only: if_False)
    then show False using t pos by simp
  qed
  have fin: "finite ?S"
  proof -
    have "?S \<subseteq> ev_time ` set es"
    proof
      fix x assume "x \<in> ?S"
      then obtain i where xi: "x = ev_time (es ! i)" and i: "i < length es" by blast
      have "es ! i \<in> set es" using i by simp
      then show "x \<in> ev_time ` set es" using xi by blast
    qed
    moreover have "finite (ev_time ` set es)" by simp
    ultimately show ?thesis by (rule finite_subset)
  qed
  have nonempty: "?S \<noteq> {}"
  proof -
    from ex obtain i where "?P i" by blast
    then have "ev_time (es ! i) \<in> ?S" by blast
    then show ?thesis by blast
  qed
  have max_t: "Max ?S = t"
  proof -
    have ex': "\<exists>i < length es.
          resource_of (ev_op (es ! i)) = r \<and>
          \<not> is_write (ev_op (es ! i)) \<and>
          ev_pid (es ! i) = p \<and>
          (\<forall>j. last_write_index es r = Some j \<longrightarrow> j < i)"
      using ex last_read_ex_iff by blast
    have "last_read_time es r p = Max ?S"
      unfolding last_read_time_def using ex' by (simp only: if_True)
    then show ?thesis using t by simp
  qed
  have max_in: "Max ?S \<in> ?S" using fin nonempty by (rule Max_in)
  then obtain i where eqi: "Max ?S = ev_time (es ! i)" and Pi: "?P i"
    by (auto simp: eq_commute)
  have "i < length es" using Pi by simp
  moreover have "resource_of (ev_op (es ! i)) = r" using Pi by simp
  moreover have "\<not> is_write (ev_op (es ! i))" using Pi by simp
  moreover have "ev_pid (es ! i) = p" using Pi by simp
  moreover have "\<forall>j. last_write_index es r = Some j \<longrightarrow> j < i" using Pi by simp
  moreover have "ev_time (es ! i) = t" using eqi max_t by simp
  ultimately show ?thesis by blast
qed

text \<open>
  Время любого чтения эпохи процесса не превосходит последнее время чтения
  этого процесса. Определение берёт максимум таких времён.
\<close>

lemma last_read_time_ge:
  assumes i: "i < length es"
    and res: "resource_of (ev_op (es ! i)) = r"
    and rd: "\<not> is_write (ev_op (es ! i))"
    and pid: "ev_pid (es ! i) = p"
    and after: "\<forall>j. last_write_index es r = Some j \<longrightarrow> j < i"
  shows "last_read_time es r p \<ge> ev_time (es ! i)"
proof -
  let ?P = "\<lambda>k. k < length es \<and>
                resource_of (ev_op (es ! k)) = r \<and>
                \<not> is_write (ev_op (es ! k)) \<and>
                ev_pid (es ! k) = p \<and>
                (\<forall>j. last_write_index es r = Some j \<longrightarrow> j < k)"
  let ?S = "{ev_time (es ! k) | k. ?P k}"
  have Pi: "?P i" using i res rd pid after by simp
  have ex: "\<exists>k. ?P k" using Pi by blast
  have fin: "finite ?S"
  proof -
    have "?S \<subseteq> ev_time ` set es"
    proof
      fix x assume "x \<in> ?S"
      then obtain k where xk: "x = ev_time (es ! k)" and k: "k < length es" by blast
      have "es ! k \<in> set es" using k by simp
      then show "x \<in> ev_time ` set es" using xk by blast
    qed
    moreover have "finite (ev_time ` set es)" by simp
    ultimately show ?thesis by (rule finite_subset)
  qed
  have inS: "ev_time (es ! i) \<in> ?S" using Pi by blast
  have ex': "\<exists>k < length es.
        resource_of (ev_op (es ! k)) = r \<and>
        \<not> is_write (ev_op (es ! k)) \<and>
        ev_pid (es ! k) = p \<and>
        (\<forall>j. last_write_index es r = Some j \<longrightarrow> j < k)"
    using ex last_read_ex_iff by blast
  have "last_read_time es r p = Max ?S"
    unfolding last_read_time_def using ex' by (simp only: if_True)
  moreover have "ev_time (es ! i) \<le> Max ?S"
    using fin inS by (rule Max_ge)
  ultimately show ?thesis by simp
qed

subsection \<open>Связь нового события с прошлым\<close>

text \<open>
  Старое событие того же процесса happens-before нового последнего события
  по правилу программного порядка.
\<close>

lemma hb_snoc_po_last:
  assumes "i < length es" and "ev_pid (es ! i) = ev_pid e"
  shows "hb (es @ [e]) i (length es)"
proof (rule hb.hb_po)
  show "i < length es" using assms(1) by simp
  show "length es < length (es @ [e])" by simp
  show "ev_pid ((es @ [e]) ! i) = ev_pid ((es @ [e]) ! length es)"
    using assms by (simp add: nth_append)
qed

text \<open>
  Старое конфликтующее событие другого процесса happens-before нового
  последнего события по правилу конфликта.
\<close>

lemma hb_snoc_cf_last:
  assumes "i < length es"
    and "ev_pid (es ! i) \<noteq> ev_pid e"
    and "conflict (ev_op (es ! i)) (ev_op e)"
  shows "hb (es @ [e]) i (length es)"
proof (rule hb.hb_cf)
  show "i < length es" using assms(1) by simp
  show "length es < length (es @ [e])" by simp
  show "ev_pid ((es @ [e]) ! i) \<noteq> ev_pid ((es @ [e]) ! length es)"
    using assms by (simp add: nth_append)
  show "conflict (ev_op ((es @ [e]) ! i)) (ev_op ((es @ [e]) ! length es))"
    using assms by (simp add: nth_append)
qed

text \<open>
  Happens-before между старыми событиями сохраняется после добавления
  нового события. Это обратное направление к \<open>hb_snoc_old\<close>.
\<close>

lemma hb_lift_snoc:
  assumes "hb es i j"
  shows "hb (es @ [e]) i j"
proof -
  have bounds: "i < j \<and> j < length es" using assms by (rule hb_bounds)
  then have "i < length es" by simp
  moreover have "j < length es" using bounds by simp
  ultimately show ?thesis using assms by (simp add: hb_snoc_same)
qed

text \<open>
  Если при полном инварианте и происхождении часов компонента события \<open>j\<close>
  для процесса события \<open>i\<close> не меньше времени \<open>i\<close>, то \<open>i\<close> не позже \<open>j\<close>, и
  при строгом порядке \<open>i\<close> happens-before \<open>j\<close>. Так наблюдение часов даёт
  happens-before.
\<close>

lemma clock_knows:
  assumes inv: "clock_inv es C"
    and orig: "clock_origin es"
    and j: "j < length es"
    and i: "i < length es"
    and pid: "ev_pid (es ! i) = q"
    and ge: "ev_vc (es ! j) q \<ge> ev_time (es ! i)"
  shows "i \<le> j \<and> (i < j \<longrightarrow> hb es i j)"
proof -
  have ti: "ev_time (es ! i) = Suc i" using inv i by (rule clock_inv_time)
  have pos: "ev_vc (es ! j) q > 0" using ge ti by simp
  have orig_all: "\<forall>i < length es. \<forall>q.
        ev_vc (es ! i) q = 0 \<or>
        (\<exists>m. m < length es \<and> m \<le> i \<and>
             ev_pid (es ! m) = q \<and>
             ev_time (es ! m) = ev_vc (es ! i) q \<and>
             (m = i \<or> hb es m i))"
    using orig unfolding clock_origin_def by simp
  have orig_j: "ev_vc (es ! j) q = 0 \<or>
      (\<exists>m. m < length es \<and> m \<le> j \<and> ev_pid (es ! m) = q \<and>
           ev_time (es ! m) = ev_vc (es ! j) q \<and> (m = j \<or> hb es m j))"
    using orig_all j by blast
  have orig_ex: "\<exists>m. m < length es \<and> m \<le> j \<and> ev_pid (es ! m) = q \<and>
           ev_time (es ! m) = ev_vc (es ! j) q \<and> (m = j \<or> hb es m j)"
  proof (rule ccontr)
    assume "\<not> ?thesis"
    then have "ev_vc (es ! j) q = 0" using orig_j by blast
    then show False using pos by simp
  qed
  then obtain m where m: "m < length es" and mj: "m \<le> j"
    and pidm: "ev_pid (es ! m) = q"
    and tm: "ev_time (es ! m) = ev_vc (es ! j) q"
    and hm: "m = j \<or> hb es m j"
    by blast
  have tm_ge: "ev_time (es ! m) \<ge> ev_time (es ! i)" using tm ge by simp
  have "Suc m \<ge> Suc i"
    using inv m i tm_ge by (simp add: clock_inv_time)
  then have im: "i \<le> m" by simp
  have ij: "i \<le> j" using im mj by simp
  show ?thesis
  proof (intro conjI impI)
    show "i \<le> j" by (rule ij)
    assume ij_lt: "i < j"
    show "hb es i j"
    proof (cases "m = i")
      case True
      then have "m \<noteq> j" using ij_lt by simp
      then have "hb es m j" using hm by simp
      then show ?thesis using True by simp
    next
      case False
      then have mi: "i < m" using im by simp
      have "hb es i m"
      proof (rule hb.hb_po)
        show "i < m" by (rule mi)
        show "m < length es" by (rule m)
        show "ev_pid (es ! i) = ev_pid (es ! m)" using pid pidm by simp
      qed
      show ?thesis
      proof (cases "m = j")
        case True
        show ?thesis
        proof (rule hb.hb_po)
          show "i < j" by (rule ij_lt)
          show "j < length es" by (rule j)
          show "ev_pid (es ! i) = ev_pid (es ! j)"
            using pid pidm True by simp
        qed
      next
        case False
        then have mj_hb: "hb es m j" using hm by simp
        show ?thesis by (rule hb.hb_tr[OF \<open>hb es i m\<close> mj_hb])
      qed
    qed
  qed
qed

text \<open>
  Для процесса, отличного от исполнившего шаг, компонента новых часов
  равна результату слияния без тика: часы процесса, последней записи и,
  для записи, чтений эпохи. Формула нужна, чтобы проследить источник
  ненулевой чужой компоненты.
\<close>

lemma clock_step_vc_other:
  assumes step: "clock_step p a t C = (C', vc)" and qp: "q \<noteq> p"
  shows "vc q =
    (if resource_of a = RLocal then cs_proc C p q
     else if is_write a
     then max (max (cs_proc C p q) (cs_write C (resource_of a) q))
            (cs_read C (resource_of a) q)
     else max (cs_proc C p q) (cs_write C (resource_of a) q))"
proof -
  have "vc = snd (clock_step p a t C)" using step by simp
  moreover have "snd (clock_step p a t C) =
      vc_tick p t
        (let vc0 = cs_proc C p;
             r = resource_of a;
             vc1 = (if r = RLocal then vc0 else vc_merge vc0 (cs_write C r))
         in if r \<noteq> RLocal \<and> is_write a then vc_merge vc1 (cs_read C r) else vc1)"
    by (rule clock_step_snd)
  ultimately have vc_eq: "vc =
      vc_tick p t
        (let vc0 = cs_proc C p;
             r = resource_of a;
             vc1 = (if r = RLocal then vc0 else vc_merge vc0 (cs_write C r))
         in if r \<noteq> RLocal \<and> is_write a then vc_merge vc1 (cs_read C r) else vc1)"
    by simp
  have "vc q =
      (let vc0 = cs_proc C p;
           r = resource_of a;
           vc1 = (if r = RLocal then vc0 else vc_merge vc0 (cs_write C r))
       in if r \<noteq> RLocal \<and> is_write a then vc_merge vc1 (cs_read C r) else vc1) q"
    using vc_eq qp by (simp add: vc_tick_other)
  then show ?thesis by (simp add: Let_def vc_merge_def)
qed

text \<open>
  Если ненулевая компонента старого события происходит из некоторого
  события процесса \<open>q\<close>, и это старое событие happens-before нового, то
  то же происхождение переносится на новое исполнение. Лемма сохраняет
  свидетеля происхождения при добавлении события.
\<close>

lemma origin_from_old_event:
  assumes orig: "clock_origin es"
    and k: "k < length es"
    and t: "ev_vc (es ! k) q = t"
    and pos: "t > 0"
    and hb_k: "hb (es @ [e]) k (length es)"
  shows "\<exists>m. m < length (es @ [e]) \<and> m \<le> length es \<and>
             ev_pid ((es @ [e]) ! m) = q \<and>
             ev_time ((es @ [e]) ! m) = t \<and>
             (m = length es \<or> hb (es @ [e]) m (length es))"
proof -
  have orig_k: "ev_vc (es ! k) q = 0 \<or>
      (\<exists>m. m < length es \<and> m \<le> k \<and> ev_pid (es ! m) = q \<and>
           ev_time (es ! m) = ev_vc (es ! k) q \<and> (m = k \<or> hb es m k))"
  proof -
    have "\<forall>i < length es. \<forall>q.
        ev_vc (es ! i) q = 0 \<or>
        (\<exists>m. m < length es \<and> m \<le> i \<and>
             ev_pid (es ! m) = q \<and>
             ev_time (es ! m) = ev_vc (es ! i) q \<and>
             (m = i \<or> hb es m i))"
      using orig unfolding clock_origin_def by simp
    then show ?thesis using k by blast
  qed
  have ex: "\<exists>m. m < length es \<and> m \<le> k \<and> ev_pid (es ! m) = q \<and>
           ev_time (es ! m) = ev_vc (es ! k) q \<and> (m = k \<or> hb es m k)"
  proof (rule ccontr)
    assume "\<not> ?thesis"
    then have "ev_vc (es ! k) q = 0" using orig_k by blast
    then show False using t pos by simp
  qed
  then obtain m where m: "m < length es" and mk: "m \<le> k"
    and pidm: "ev_pid (es ! m) = q"
    and tm: "ev_time (es ! m) = ev_vc (es ! k) q"
    and hm: "m = k \<or> hb es m k"
    by blast
  have m_lt: "m < length (es @ [e])" using m by simp
  have m_le: "m \<le> length es" using m by simp
  have pid_new: "ev_pid ((es @ [e]) ! m) = q" using pidm m by (simp add: nth_append)
  have time_new: "ev_time ((es @ [e]) ! m) = t" using tm t m by (simp add: nth_append)
  have hb_m: "hb (es @ [e]) m (length es)"
  proof (cases "m = k")
    case True
    then show ?thesis using hb_k by simp
  next
    case False
    then have "hb es m k" using hm by simp
    then have "hb (es @ [e]) m k" by (rule hb_lift_snoc)
    moreover have "hb (es @ [e]) k (length es)" by (rule hb_k)
    ultimately show ?thesis by (rule hb.hb_tr)
  qed
  show ?thesis using m_lt m_le pid_new time_new hb_m by blast
qed

text \<open>
  Последнее событие процесса happens-before нового события того же процесса.
  Через эту связь новое событие наследует происхождение часов процесса.
\<close>

lemma last_proc_hb_snoc:
  assumes li: "last_index es p = Some k" and ep: "ev_pid e = p"
  shows "hb (es @ [e]) k (length es)"
proof -
  have k: "k < length es" and pidk: "ev_pid (es ! k) = p"
    using li last_index_someD by auto
  show ?thesis
  proof (rule hb_snoc_po_last)
    show "k < length es" by (rule k)
    show "ev_pid (es ! k) = ev_pid e" using pidk ep by simp
  qed
qed

text \<open>
  Последняя запись ресурса happens-before нового события, которое трогает
  тот же нелокальный ресурс: либо это тот же процесс, либо конфликт.
  Через эту связь наследуется происхождение часов записи.
\<close>

lemma last_write_hb_snoc:
  assumes lw: "last_write_index es r = Some k"
    and r: "resource_of (ev_op e) = r"
    and nl: "r \<noteq> RLocal"
  shows "hb (es @ [e]) k (length es)"
proof -
  have k: "k < length es"
    and wr: "is_write (ev_op (es ! k))"
    and res: "resource_of (ev_op (es ! k)) = r"
    using lw last_write_someD by auto
  show ?thesis
  proof (cases "ev_pid (es ! k) = ev_pid e")
    case True
    show ?thesis by (rule hb_snoc_po_last[OF k True])
  next
    case False
    have cf: "conflict (ev_op (es ! k)) (ev_op e)"
      using res r nl wr by (simp add: conflict_def)
    show ?thesis by (rule hb_snoc_cf_last[OF k False cf])
  qed
qed

text \<open>
  Чтение ресурса happens-before новой записи того же нелокального ресурса.
  Через эту связь запись наследует происхождение часов чтения эпохи.
\<close>

lemma last_read_hb_snoc:
  assumes rd: "resource_of (ev_op (es ! i)) = r"
    and nw: "\<not> is_write (ev_op (es ! i))"
    and i: "i < length es"
    and wr_e: "is_write (ev_op e)"
    and res_e: "resource_of (ev_op e) = r"
    and nl: "r \<noteq> RLocal"
  shows "hb (es @ [e]) i (length es)"
proof (cases "ev_pid (es ! i) = ev_pid e")
  case True
  show ?thesis by (rule hb_snoc_po_last[OF i True])
next
  case False
  have cf: "conflict (ev_op (es ! i)) (ev_op e)"
    using rd res_e nl wr_e by (simp add: conflict_def)
  show ?thesis by (rule hb_snoc_cf_last[OF i False cf])
qed

text \<open>
  Если до шага выполнены структурный инвариант и происхождение, то после
  добавления события происхождение сохраняется. Для старых событий
  свидетель переносится. Для нового события ненулевая чужая компонента
  приходит из часов процесса, записи или чтения и потому имеет свидетеля.
\<close>

lemma clock_origin_snoc:
  assumes inv: "clock_struct es C"
    and orig: "clock_origin es"
    and step: "clock_step p a (Suc (length es)) C = (C', vc)"
    and e_def: "e = VcEvent p a (Suc (length es)) vc"
  shows "clock_origin (es @ [e])"
proof (unfold clock_origin_def, intro allI impI)
  fix i q
  assume i: "i < length (es @ [e])"
  show "ev_vc ((es @ [e]) ! i) q = 0 \<or>
        (\<exists>m. m < length (es @ [e]) \<and> m \<le> i \<and>
             ev_pid ((es @ [e]) ! m) = q \<and>
             ev_time ((es @ [e]) ! m) = ev_vc ((es @ [e]) ! i) q \<and>
             (m = i \<or> hb (es @ [e]) m i))"
  proof (cases "i < length es")
    case old: True
    have nth: "(es @ [e]) ! i = es ! i" using old by (simp add: nth_append)
    have orig_i: "ev_vc (es ! i) q = 0 \<or>
        (\<exists>m. m < length es \<and> m \<le> i \<and> ev_pid (es ! m) = q \<and>
             ev_time (es ! m) = ev_vc (es ! i) q \<and> (m = i \<or> hb es m i))"
    proof -
      have "\<forall>i < length es. \<forall>q.
          ev_vc (es ! i) q = 0 \<or>
          (\<exists>m. m < length es \<and> m \<le> i \<and>
               ev_pid (es ! m) = q \<and>
               ev_time (es ! m) = ev_vc (es ! i) q \<and>
               (m = i \<or> hb es m i))"
        using orig unfolding clock_origin_def by simp
      then have allq: "\<forall>q. ev_vc (es ! i) q = 0 \<or>
          (\<exists>m. m < length es \<and> m \<le> i \<and> ev_pid (es ! m) = q \<and>
               ev_time (es ! m) = ev_vc (es ! i) q \<and> (m = i \<or> hb es m i))"
        using old by simp
      show ?thesis using allq by (rule spec[where x = q])
    qed
    show ?thesis
    proof (cases "ev_vc (es ! i) q = 0")
      case True
      then show ?thesis using nth by simp
    next
      case nz: False
      have exm: "\<exists>m. m < length es \<and> m \<le> i \<and> ev_pid (es ! m) = q \<and>
             ev_time (es ! m) = ev_vc (es ! i) q \<and> (m = i \<or> hb es m i)"
      proof (cases "ev_vc (es ! i) q = 0")
        case True then show ?thesis using nz by simp
      next
        case False then show ?thesis using orig_i by simp
      qed
      then obtain m where m: "m < length es" and mi: "m \<le> i"
        and pidm: "ev_pid (es ! m) = q"
        and tm: "ev_time (es ! m) = ev_vc (es ! i) q"
        and hm: "m = i \<or> hb es m i"
        by (elim exE conjE)
      show ?thesis
      proof (rule disjI2)
        show "\<exists>m. m < length (es @ [e]) \<and> m \<le> i \<and>
             ev_pid ((es @ [e]) ! m) = q \<and>
             ev_time ((es @ [e]) ! m) = ev_vc ((es @ [e]) ! i) q \<and>
             (m = i \<or> hb (es @ [e]) m i)"
        proof (rule exI[where x = m], intro conjI)
          show "m < length (es @ [e])" using m by simp
          show "m \<le> i" by (rule mi)
          show "ev_pid ((es @ [e]) ! m) = q" using pidm m by (simp add: nth_append)
          show "ev_time ((es @ [e]) ! m) = ev_vc ((es @ [e]) ! i) q"
            using tm nth m by (simp add: nth_append)
          show "m = i \<or> hb (es @ [e]) m i"
          proof (cases "m = i")
            case True then show ?thesis by simp
          next
            case False
            then have "hb es m i" using hm by simp
            then have "hb (es @ [e]) m i" by (rule hb_lift_snoc)
            then show ?thesis by simp
          qed
        qed
      qed
    qed
  next
    case new: False
    then have ie: "i = length es" using i by simp
    have nth_e: "(es @ [e]) ! length es = e" by simp
    have vc_e: "ev_vc e = vc" using e_def by simp
    have time_e: "ev_time e = Suc (length es)" using e_def by simp
    have pid_e: "ev_pid e = p" using e_def by simp
    show ?thesis
    proof (cases "vc q = 0")
      case True
      then show ?thesis using ie nth_e vc_e by simp
    next
      case pos: False
      show ?thesis
      proof (cases "q = p")
        case True
        have "vc p = Suc (length es)"
        proof -
          have "snd (clock_step p a (Suc (length es)) C) p = Suc (length es)"
            by (rule clock_step_time)
          then show ?thesis using step by simp
        qed
        then have "ev_vc ((es @ [e]) ! i) q = ev_time ((es @ [e]) ! i)"
          using ie nth_e vc_e time_e True by simp
        moreover have "ev_pid ((es @ [e]) ! i) = q"
          using ie nth_e pid_e True by simp
        show ?thesis
        proof (rule disjI2, rule exI[where x = "length es"], intro conjI)
          show "length es < length (es @ [e])" by simp
          show "length es \<le> i" using ie by simp
          show "ev_pid ((es @ [e]) ! length es) = q"
            using nth_e pid_e \<open>q = p\<close> by simp
          show "ev_time ((es @ [e]) ! length es) = ev_vc ((es @ [e]) ! i) q"
            using ie nth_e vc_e time_e \<open>q = p\<close> \<open>vc p = Suc (length es)\<close> by simp
          show "length es = i \<or> hb (es @ [e]) (length es) i" using ie by simp
        qed
      next
        case qp: False
        have vc_q: "vc q =
            (if resource_of a = RLocal then cs_proc C p q
             else if is_write a
             then max (max (cs_proc C p q) (cs_write C (resource_of a) q))
                    (cs_read C (resource_of a) q)
             else max (cs_proc C p q) (cs_write C (resource_of a) q))"
          by (rule clock_step_vc_other[OF step qp])
        have from_proc: "cs_proc C p q = vc q \<Longrightarrow>
            \<exists>m. m < length (es @ [e]) \<and> m \<le> length es \<and>
                ev_pid ((es @ [e]) ! m) = q \<and>
                ev_time ((es @ [e]) ! m) = vc q \<and>
                (m = length es \<or> hb (es @ [e]) m (length es))"
        proof -
          assume src: "cs_proc C p q = vc q"
          show ?thesis
          proof (cases "last_index es p")
            case None
            then have "cs_proc C p = vc_zero" using inv by (simp add: clock_struct_proc)
            then have "cs_proc C p q = 0" by (simp add: vc_zero_def)
            then have "vc q = 0" using src by simp
            then show ?thesis using pos by simp
          next
            case (Some k)
            have k: "k < length es" using Some last_index_someD by simp
            have "cs_proc C p = ev_vc (es ! k)" using inv Some by (simp add: clock_struct_proc)
            then have tk: "ev_vc (es ! k) q = vc q" using src by simp
            have hb_k: "hb (es @ [e]) k (length es)"
              by (rule last_proc_hb_snoc[OF Some]) (simp add: e_def)
            have "vc q > 0" using pos by simp
            then show ?thesis
              using origin_from_old_event[OF orig k tk] hb_k by simp
          qed
        qed
        have from_write: "resource_of a \<noteq> RLocal \<Longrightarrow>
            cs_write C (resource_of a) q = vc q \<Longrightarrow>
            \<exists>m. m < length (es @ [e]) \<and> m \<le> length es \<and>
                ev_pid ((es @ [e]) ! m) = q \<and>
                ev_time ((es @ [e]) ! m) = vc q \<and>
                (m = length es \<or> hb (es @ [e]) m (length es))"
        proof -
          assume nl: "resource_of a \<noteq> RLocal" and src: "cs_write C (resource_of a) q = vc q"
          show ?thesis
          proof (cases "last_write_index es (resource_of a)")
            case None
            then have "cs_write C (resource_of a) = vc_zero"
              using inv nl by (simp add: clock_struct_write)
            then have "vc q = 0" using src by (simp add: vc_zero_def)
            then show ?thesis using pos by simp
          next
            case (Some k)
            have k: "k < length es" using Some last_write_someD by simp
            have "cs_write C (resource_of a) = ev_vc (es ! k)"
              using inv nl Some by (simp add: clock_struct_write)
            then have tk: "ev_vc (es ! k) q = vc q" using src by simp
            have hb_k: "hb (es @ [e]) k (length es)"
              by (rule last_write_hb_snoc[OF Some]) (simp_all add: e_def nl)
            have "vc q > 0" using pos by simp
            then show ?thesis
              using origin_from_old_event[OF orig k tk] hb_k by simp
          qed
        qed
        have from_read: "resource_of a \<noteq> RLocal \<Longrightarrow> is_write a \<Longrightarrow>
            cs_read C (resource_of a) q = vc q \<Longrightarrow>
            \<exists>m. m < length (es @ [e]) \<and> m \<le> length es \<and>
                ev_pid ((es @ [e]) ! m) = q \<and>
                ev_time ((es @ [e]) ! m) = vc q \<and>
                (m = length es \<or> hb (es @ [e]) m (length es))"
        proof -
          assume nl: "resource_of a \<noteq> RLocal" and wr: "is_write a"
            and src: "cs_read C (resource_of a) q = vc q"
          have rt: "last_read_clock es (resource_of a) q = vc q"
            using inv nl src by (simp add: clock_struct_read)
          have "vc q > 0" using pos by simp
          then have "last_read_clock es (resource_of a) q > 0" using rt by simp
          then obtain m where ep: "epoch_read es (resource_of a) m"
            and tm0: "ev_vc (es ! m) q = last_read_clock es (resource_of a) q"
            by (blast dest: last_read_clock_witness)
          have tm: "ev_vc (es ! m) q = vc q" using tm0 rt by simp
          have m: "m < length es"
            and resm: "resource_of (ev_op (es ! m)) = resource_of a"
            and rdm: "\<not> is_write (ev_op (es ! m))"
            using ep by (auto simp: epoch_read_def)
          have hb_m: "hb (es @ [e]) m (length es)"
            by (rule last_read_hb_snoc[OF resm rdm m]) (simp_all add: e_def wr nl)
          have posq: "vc q > 0" using pos by simp
          then show ?thesis
            using origin_from_old_event[OF orig m tm posq] hb_m by simp
        qed
        have src_ex:
          "\<exists>m. m < length (es @ [e]) \<and> m \<le> length es \<and>
               ev_pid ((es @ [e]) ! m) = q \<and>
               ev_time ((es @ [e]) ! m) = vc q \<and>
               (m = length es \<or> hb (es @ [e]) m (length es))"
        proof (cases "resource_of a = RLocal")
          case True
          then have "cs_proc C p q = vc q" using vc_q by simp
          then show ?thesis by (rule from_proc)
        next
          case nl: False
          show ?thesis
          proof (cases "is_write a")
            case wr: True
            have mx: "vc q = max (max (cs_proc C p q) (cs_write C (resource_of a) q))
                                  (cs_read C (resource_of a) q)"
              using vc_q nl wr by simp
            show ?thesis
            proof (cases "vc q = cs_read C (resource_of a) q")
              case True
              then show ?thesis using from_read nl wr by simp
            next
              case False
              then have "vc q = max (cs_proc C p q) (cs_write C (resource_of a) q)"
                using mx by simp
              then show ?thesis
              proof (cases "vc q = cs_write C (resource_of a) q")
                case True
                then show ?thesis using from_write nl by simp
              next
                case nw: False
                have "max (cs_proc C p q) (cs_write C (resource_of a) q) =
                        cs_proc C p q \<or>
                      max (cs_proc C p q) (cs_write C (resource_of a) q) =
                        cs_write C (resource_of a) q"
                  by (simp add: max_def)
                then have "vc q = cs_proc C p q"
                  using nw \<open>vc q = max (cs_proc C p q) (cs_write C (resource_of a) q)\<close>
                  by simp
                then show ?thesis using from_proc by simp
              qed
            qed
          next
            case rd: False
            have mx: "vc q = max (cs_proc C p q) (cs_write C (resource_of a) q)"
              using vc_q nl rd by simp
            show ?thesis
            proof (cases "vc q = cs_write C (resource_of a) q")
              case True
              then show ?thesis using from_write nl by simp
            next
              case nw: False
              have "max (cs_proc C p q) (cs_write C (resource_of a) q) =
                      cs_proc C p q \<or>
                    max (cs_proc C p q) (cs_write C (resource_of a) q) =
                      cs_write C (resource_of a) q"
                by (simp add: max_def)
              then have "vc q = cs_proc C p q" using nw mx by simp
              then show ?thesis using from_proc by simp
            qed
          qed
        qed
        then obtain m where m: "m < length (es @ [e])" and mle: "m \<le> length es"
          and pidm: "ev_pid ((es @ [e]) ! m) = q"
          and tm: "ev_time ((es @ [e]) ! m) = vc q"
          and hm: "m = length es \<or> hb (es @ [e]) m (length es)"
          by (elim exE conjE)
        show ?thesis
        proof (rule disjI2, rule exI[where x = m], intro conjI)
          show "m < length (es @ [e])" by (rule m)
          show "m \<le> i" using mle ie by simp
          show "ev_pid ((es @ [e]) ! m) = q" by (rule pidm)
          show "ev_time ((es @ [e]) ! m) = ev_vc ((es @ [e]) ! i) q"
            using tm ie nth_e vc_e by simp
          show "m = i \<or> hb (es @ [e]) m i" using hm ie by simp
        qed
      qed
    qed
  qed
qed

text \<open>
  Вариант \<open>clock_knows\<close>, которому вместо полного инварианта достаточно
  согласованности времён с индексами и происхождения часов. Он нужен,
  когда совпадение \<open>sees\<close> с \<open>hb\<close> ещё только доказывается.
\<close>

lemma clock_knows_origin:
  assumes times: "\<forall>i < length es. ev_time (es ! i) = Suc i"
    and orig: "clock_origin es"
    and j: "j < length es"
    and i: "i < length es"
    and pid: "ev_pid (es ! i) = q"
    and ge: "ev_vc (es ! j) q \<ge> ev_time (es ! i)"
  shows "i \<le> j \<and> (i < j \<longrightarrow> hb es i j)"
proof -
  have ti: "ev_time (es ! i) = Suc i" using times i by simp
  have pos: "ev_vc (es ! j) q > 0" using ge ti by simp
  have orig_all: "\<forall>i < length es. \<forall>q.
        ev_vc (es ! i) q = 0 \<or>
        (\<exists>m. m < length es \<and> m \<le> i \<and>
             ev_pid (es ! m) = q \<and>
             ev_time (es ! m) = ev_vc (es ! i) q \<and>
             (m = i \<or> hb es m i))"
    using orig unfolding clock_origin_def by simp
  have orig_j: "ev_vc (es ! j) q = 0 \<or>
      (\<exists>m. m < length es \<and> m \<le> j \<and> ev_pid (es ! m) = q \<and>
           ev_time (es ! m) = ev_vc (es ! j) q \<and> (m = j \<or> hb es m j))"
    using orig_all j by simp
  have orig_ex: "\<exists>m. m < length es \<and> m \<le> j \<and> ev_pid (es ! m) = q \<and>
           ev_time (es ! m) = ev_vc (es ! j) q \<and> (m = j \<or> hb es m j)"
  proof (cases "ev_vc (es ! j) q = 0")
    case True then show ?thesis using pos by simp
  next
    case False then show ?thesis using orig_j by simp
  qed
  then obtain m where m: "m < length es" and mj: "m \<le> j"
    and pidm: "ev_pid (es ! m) = q"
    and tm: "ev_time (es ! m) = ev_vc (es ! j) q"
    and hm: "m = j \<or> hb es m j"
    by (elim exE conjE)
  have tm_ge: "ev_time (es ! m) \<ge> ev_time (es ! i)" using tm ge by simp
  have "Suc m \<ge> Suc i" using times m i tm_ge by simp
  then have im: "i \<le> m" by simp
  have ij: "i \<le> j" using im mj by simp
  show ?thesis
  proof (intro conjI impI)
    show "i \<le> j" by (rule ij)
    assume ij_lt: "i < j"
    show "hb es i j"
    proof (cases "m = i")
      case True
      then have "m \<noteq> j" using ij_lt by simp
      then have "hb es m j" using hm by simp
      then show ?thesis using True by simp
    next
      case False
      then have mi: "i < m" using im by simp
      have him: "hb es i m"
      proof (rule hb.hb_po)
        show "i < m" by (rule mi)
        show "m < length es" by (rule m)
        show "ev_pid (es ! i) = ev_pid (es ! m)" using pid pidm by simp
      qed
      show ?thesis
      proof (cases "m = j")
        case True
        show ?thesis
        proof (rule hb.hb_po)
          show "i < j" by (rule ij_lt)
          show "j < length es" by (rule j)
          show "ev_pid (es ! i) = ev_pid (es ! j)"
            using pid pidm True by simp
        qed
      next
        case False
        then have mj_hb: "hb es m j" using hm by simp
        show ?thesis by (rule hb.hb_tr[OF him mj_hb])
      qed
    qed
  qed
qed

section \<open>Новое событие видит предшественников\<close>

text \<open>
  Чужая компонента новых часов не меньше той же компоненты текущих часов
  процесса. Шаг наследует программный порядок.
\<close>

lemma clock_step_ge_proc:
  assumes step: "clock_step p a t C = (C', vc)" and qp: "q \<noteq> p"
  shows "cs_proc C p q \<le> vc q"
proof -
  have vc_q: "vc q =
      (if resource_of a = RLocal then cs_proc C p q
       else if is_write a
       then max (max (cs_proc C p q) (cs_write C (resource_of a) q))
              (cs_read C (resource_of a) q)
       else max (cs_proc C p q) (cs_write C (resource_of a) q))"
    by (rule clock_step_vc_other[OF step qp])
  show ?thesis using vc_q by (simp add: max.coboundedI1)
qed

text \<open>
  Новое событие видит каждое прошлое событие того же процесса: собственная
  компонента новых часов равна новому времени, которое больше прошлых времён.
\<close>

lemma sees_new_po:
  assumes step: "clock_step p a (Suc (length es)) C = (C', vc)"
    and e_def: "e = VcEvent p a (Suc (length es)) vc"
    and i: "i < length es"
    and pid: "ev_pid (es ! i) = p"
    and times: "\<forall>k < length es. ev_time (es ! k) = Suc k"
  shows "sees (es @ [e]) (length es) i"
proof -
  have "vc p = Suc (length es)"
  proof -
    have "snd (clock_step p a (Suc (length es)) C) p = Suc (length es)"
      by (rule clock_step_time)
    then show ?thesis using step by simp
  qed
  moreover have "ev_time (es ! i) = Suc i" using times i by simp
  ultimately have "vc (ev_pid (es ! i)) \<ge> ev_time (es ! i)"
    using pid i by simp
  show ?thesis
    unfolding sees_def
  proof (intro conjI)
    show "i < length es" by (rule i)
    show "length es < length (es @ [e])" by simp
    show "ev_vc ((es @ [e]) ! length es) (ev_pid ((es @ [e]) ! i))
            \<ge> ev_time ((es @ [e]) ! i)"
      using i e_def pid \<open>vc p = Suc (length es)\<close> times
      by (simp add: nth_append)
  qed
qed

text \<open>
  Если новое событие видит старое, то при согласованных временах и
  происхождении старое событие happens-before нового. Это направление
  \<open>sees\<close> влечёт \<open>hb\<close> для пары с новым событием.
\<close>

lemma sees_snoc_imp_hb:
  assumes times: "\<forall>k < length (es @ [e]). ev_time ((es @ [e]) ! k) = Suc k"
    and orig: "clock_origin (es @ [e])"
    and i: "i < length es"
    and sees: "sees (es @ [e]) (length es) i"
  shows "hb (es @ [e]) i (length es)"
proof -
  have ge: "ev_vc ((es @ [e]) ! length es) (ev_pid ((es @ [e]) ! i))
              \<ge> ev_time ((es @ [e]) ! i)"
    using sees by (simp add: sees_def)
  have j: "length es < length (es @ [e])" by simp
  have i_lt: "i < length (es @ [e])" using i by simp
  have pid: "ev_pid ((es @ [e]) ! i) = ev_pid ((es @ [e]) ! i)" by simp
  have knows: "i \<le> length es \<and>
        (i < length es \<longrightarrow> hb (es @ [e]) i (length es))"
    by (rule clock_knows_origin[OF times orig j i_lt pid ge])
  then show ?thesis using i by simp
qed

text \<open>
  Для нелокальной операции чужая компонента новых часов не меньше той же
  компоненты часов последней записи ресурса. Шаг видит последнюю запись.
\<close>

lemma clock_step_ge_write:
  assumes step: "clock_step p a t C = (C', vc)"
    and nl: "resource_of a \<noteq> RLocal"
    and qp: "q \<noteq> p"
  shows "cs_write C (resource_of a) q \<le> vc q"
proof -
  have vc_q: "vc q =
      (if resource_of a = RLocal then cs_proc C p q
       else if is_write a
       then max (max (cs_proc C p q) (cs_write C (resource_of a) q))
              (cs_read C (resource_of a) q)
       else max (cs_proc C p q) (cs_write C (resource_of a) q))"
    by (rule clock_step_vc_other[OF step qp])
  show ?thesis using vc_q nl by (simp add: max.coboundedI1 max.coboundedI2)
qed

text \<open>
  Для нелокальной записи чужая компонента новых часов не меньше той же
  компоненты часов чтения эпохи. Запись видит читателей после последней записи.
\<close>

lemma clock_step_ge_read:
  assumes step: "clock_step p a t C = (C', vc)"
    and nl: "resource_of a \<noteq> RLocal"
    and wr: "is_write a"
    and qp: "q \<noteq> p"
  shows "cs_read C (resource_of a) q \<le> vc q"
proof -
  have vc_q: "vc q =
      (if resource_of a = RLocal then cs_proc C p q
       else if is_write a
       then max (max (cs_proc C p q) (cs_write C (resource_of a) q))
              (cs_read C (resource_of a) q)
       else max (cs_proc C p q) (cs_write C (resource_of a) q))"
    by (rule clock_step_vc_other[OF step qp])
  show ?thesis using vc_q nl wr by (simp add: max.coboundedI2)
qed

text \<open>
  При полном инварианте новое событие видит каждое прошлое конфликтующее
  событие другого процесса. Если прошлое событие — запись, сведения идут
  через последнюю запись. Если это чтение, то либо его уже перекрыла более
  поздняя запись, либо оно ещё в эпохе и видно через часы чтения.
\<close>

lemma sees_new_cf:
  assumes inv: "clock_inv es C"
    and step: "clock_step p a (Suc (length es)) C = (C', vc)"
    and e_def: "e = VcEvent p a (Suc (length es)) vc"
    and i: "i < length es"
    and pid: "ev_pid (es ! i) \<noteq> p"
    and cf: "conflict (ev_op (es ! i)) a"
  shows "sees (es @ [e]) (length es) i"
proof -
  have nl: "resource_of a \<noteq> RLocal"
    and res: "resource_of (ev_op (es ! i)) = resource_of a"
    and wr: "is_write (ev_op (es ! i)) \<or> is_write a"
    using cf by (auto simp: conflict_def)
  have ge: "vc (ev_pid (es ! i)) \<ge> ev_time (es ! i)"
  proof (cases "is_write (ev_op (es ! i))")
    case wr_i: True
    have exw: "\<exists>k < length es.
        resource_of (ev_op (es ! k)) = resource_of a \<and> is_write (ev_op (es ! k))"
      using i res wr_i by blast
    then have lw_some: "last_write_index es (resource_of a) \<noteq> None"
      by (simp add: last_write_none_iff)
    then obtain k where lw: "last_write_index es (resource_of a) = Some k"
      by auto
    have lwD: "k < length es \<and>
          resource_of (ev_op (es ! k)) = resource_of a \<and>
          is_write (ev_op (es ! k)) \<and>
          (\<forall>j < length es.
             resource_of (ev_op (es ! j)) = resource_of a \<and>
             is_write (ev_op (es ! j)) \<longrightarrow> j \<le> k)"
      using lw by (rule last_write_someD)
    have k: "k < length es" using lwD by simp
    have ik: "i \<le> k" using lwD i res wr_i by simp
    have wk: "cs_write C (resource_of a) = ev_vc (es ! k)"
      using inv nl lw by (simp add: clock_inv_write)
    have "cs_write C (resource_of a) (ev_pid (es ! i)) \<ge> ev_time (es ! i)"
    proof (cases "i = k")
      case True
      have "ev_vc (es ! i) (ev_pid (es ! i)) = ev_time (es ! i)"
        by (rule clock_inv_pid[OF inv i])
      then show ?thesis using wk True by simp
    next
      case False
      then have ik_lt: "i < k" using ik by simp
      have "hb es i k"
      proof (cases "ev_pid (es ! i) = ev_pid (es ! k)")
        case True
        show ?thesis
        proof (rule hb.hb_po)
          show "i < k" by (rule ik_lt)
          show "k < length es" by (rule k)
          show "ev_pid (es ! i) = ev_pid (es ! k)" by (rule True)
        qed
      next
        case False
        show ?thesis
        proof (rule hb.hb_cf)
          show "i < k" by (rule ik_lt)
          show "k < length es" by (rule k)
          show "ev_pid (es ! i) \<noteq> ev_pid (es ! k)" by (rule False)
          show "conflict (ev_op (es ! i)) (ev_op (es ! k))"
            using res nl wr_i lwD by (simp add: conflict_def)
        qed
      qed
      then have "sees es k i" using inv i k ik_lt by (simp add: clock_inv_sees)
      then show ?thesis using wk by (simp add: sees_def)
    qed
    moreover have "cs_write C (resource_of a) (ev_pid (es ! i)) \<le> vc (ev_pid (es ! i))"
      by (rule clock_step_ge_write[OF step nl pid])
    ultimately show ?thesis by simp
  next
    case rd_i: False
    then have wr_a: "is_write a" using wr by simp
    show ?thesis
    proof (cases "\<exists>j. last_write_index es (resource_of a) = Some j \<and> i < j")
      case True
      then obtain j where lw: "last_write_index es (resource_of a) = Some j" and ij: "i < j"
        by blast
      have j_lt: "j < length es" using lw last_write_someD by simp
      have wr_j: "is_write (ev_op (es ! j))"
        and res_j: "resource_of (ev_op (es ! j)) = resource_of a"
        using lw last_write_someD by auto
      have hb_ij: "hb es i j"
      proof (cases "ev_pid (es ! i) = ev_pid (es ! j)")
        case True
        show ?thesis
        proof (rule hb.hb_po)
          show "i < j" by (rule ij)
          show "j < length es" by (rule j_lt)
          show "ev_pid (es ! i) = ev_pid (es ! j)" by (rule True)
        qed
      next
        case False
        show ?thesis
        proof (rule hb.hb_cf)
          show "i < j" by (rule ij)
          show "j < length es" by (rule j_lt)
          show "ev_pid (es ! i) \<noteq> ev_pid (es ! j)" by (rule False)
          show "conflict (ev_op (es ! i)) (ev_op (es ! j))"
            using res res_j nl wr_j by (simp add: conflict_def)
        qed
      qed
      have sees_ij: "sees es j i"
        using clock_inv_sees[OF inv i j_lt ij] hb_ij by simp
      have wk: "cs_write C (resource_of a) = ev_vc (es ! j)"
        using inv nl lw by (simp add: clock_inv_write)
      have "ev_vc (es ! j) (ev_pid (es ! i)) \<ge> ev_time (es ! i)"
        using sees_ij by (simp add: sees_def)
      moreover have "cs_write C (resource_of a) (ev_pid (es ! i))
            \<le> vc (ev_pid (es ! i))"
        by (rule clock_step_ge_write[OF step nl pid])
      ultimately show ?thesis using wk by simp
    next
      case False
      have after: "\<forall>j. last_write_index es (resource_of a) = Some j \<longrightarrow> j < i"
      proof (intro allI impI)
        fix j assume lw: "last_write_index es (resource_of a) = Some j"
        have "\<not> i < j" using False lw by blast
        moreover have "i \<noteq> j"
        proof
          assume "i = j"
          then have "is_write (ev_op (es ! i))"
            using lw last_write_someD by simp
          then show False using rd_i by simp
        qed
        ultimately show "j < i" by simp
      qed
      have ep: "epoch_read es (resource_of a) i"
        using i res rd_i after by (simp add: epoch_read_def)
      have "ev_vc (es ! i) (ev_pid (es ! i)) = ev_time (es ! i)"
        by (rule clock_inv_pid[OF inv i])
      moreover have "ev_vc (es ! i) (ev_pid (es ! i))
            \<le> last_read_clock es (resource_of a) (ev_pid (es ! i))"
        by (rule last_read_clock_ge[OF ep])
      moreover have "cs_read C (resource_of a) =
            last_read_clock es (resource_of a)"
        using inv nl by (rule clock_inv_read)
      moreover have "cs_read C (resource_of a) (ev_pid (es ! i))
            \<le> vc (ev_pid (es ! i))"
        by (rule clock_step_ge_read[OF step nl wr_a pid])
      ultimately show ?thesis by simp
    qed
  qed
  show ?thesis
    unfolding sees_def
  proof (intro conjI)
    show "i < length es" by (rule i)
    show "length es < length (es @ [e])" by simp
    show "ev_vc ((es @ [e]) ! length es) (ev_pid ((es @ [e]) ! i))
            \<ge> ev_time ((es @ [e]) ! i)"
      using i e_def ge by (simp add: nth_append)
  qed
qed

subsection \<open>Монотонность часов нового события\<close>

text \<open>
  Часы прошлого события того же процесса не превосходят часы нового события.
  Это монотонность шага вдоль программного порядка.
\<close>

lemma mono_new_po:
  assumes inv: "clock_inv es C"
    and step: "clock_step p a (Suc (length es)) C = (C', vc)"
    and e_def: "e = VcEvent p a (Suc (length es)) vc"
    and i: "i < length es"
    and pid: "ev_pid (es ! i) = p"
  shows "vc_le (ev_vc (es ! i)) vc"
proof (unfold vc_le_def, intro allI)
  fix q
  show "ev_vc (es ! i) q \<le> vc q"
  proof (cases "last_index es p")
    case None
    have "\<exists>k < length es. ev_pid (es ! k) = p" using i pid by blast
    then show ?thesis using None by (simp add: last_index_none_iff)
  next
    case (Some k)
    have k: "k < length es" and pidk: "ev_pid (es ! k) = p" and maxk: "\<forall>j < length es. ev_pid (es ! j) = p \<longrightarrow> j \<le> k"
      using Some last_index_someD by auto
    have ik: "i \<le> k" using maxk i pid by simp
    have proc_k: "cs_proc C p = ev_vc (es ! k)"
      using inv Some by (simp add: clock_inv_proc)
    have le_k: "ev_vc (es ! i) q \<le> ev_vc (es ! k) q"
    proof (cases "i = k")
      case True then show ?thesis by simp
    next
      case False
      then have "i < k" using ik by simp
      have "hb es i k"
      proof (rule hb.hb_po)
        show "i < k" using False ik by simp
        show "k < length es" by (rule k)
        show "ev_pid (es ! i) = ev_pid (es ! k)" using pid pidk by simp
      qed
      then have hb_ik: "hb es i k" by simp
      have "vc_le (ev_vc (es ! i)) (ev_vc (es ! k))"
        by (rule clock_inv_mono[OF inv hb_ik])
      then show ?thesis by (simp add: vc_le_def)
    qed
    show ?thesis
    proof (cases "q = p")
      case True
      have "ev_vc (es ! i) p = ev_time (es ! i)"
      proof -
        have "ev_vc (es ! i) (ev_pid (es ! i)) = ev_time (es ! i)"
          by (rule clock_inv_pid[OF inv i])
        then show ?thesis using pid by simp
      qed
      moreover have "ev_time (es ! i) = Suc i" using inv i by (rule clock_inv_time)
      moreover have "vc p = Suc (length es)"
      proof -
        have "snd (clock_step p a (Suc (length es)) C) p = Suc (length es)"
          by (rule clock_step_time)
        then show ?thesis using step by simp
      qed
      ultimately show ?thesis using True i by simp
    next
      case False
      have "cs_proc C p q \<le> vc q" by (rule clock_step_ge_proc[OF step False])
      then show ?thesis using le_k proc_k by simp
    qed
  qed
qed

text \<open>
  Если прошлое событие связано с новым напрямую — тот же процесс или
  конфликт — то новое событие его видит. Это базовый случай направления
  \<open>hb\<close> влечёт \<open>sees\<close>.
\<close>

lemma hb_new_imp_sees_direct:
  assumes inv: "clock_inv es C"
    and step: "clock_step p a (Suc (length es)) C = (C', vc)"
    and e_def: "e = VcEvent p a (Suc (length es)) vc"
    and i: "i < length es"
    and hb: "hb (es @ [e]) i (length es)"
    and direct: "ev_pid (es ! i) = p \<or> conflict (ev_op (es ! i)) a"
  shows "sees (es @ [e]) (length es) i"
proof (cases "ev_pid (es ! i) = p")
  case True
  have times: "\<forall>k < length es. ev_time (es ! k) = Suc k"
  proof (intro allI impI)
    fix k assume k: "k < length es"
    show "ev_time (es ! k) = Suc k" by (rule clock_inv_time[OF inv k])
  qed
  show ?thesis by (rule sees_new_po[OF step e_def i True times])
next
  case False
  then have cf: "conflict (ev_op (es ! i)) a" using direct by simp
  show ?thesis by (rule sees_new_cf[OF inv step e_def i False cf])
qed

text \<open>
  Часы прошлой конфликтующей записи другого процесса не превосходят часы
  нового события. Сведения проходят через последнюю запись ресурса и
  монотонность до неё.
\<close>

lemma mono_new_cf_write:
  assumes inv: "clock_inv es C"
    and step: "clock_step p a (Suc (length es)) C = (C', vc)"
    and i: "i < length es"
    and pid: "ev_pid (es ! i) \<noteq> p"
    and cf: "conflict (ev_op (es ! i)) a"
    and wr_i: "is_write (ev_op (es ! i))"
  shows "vc_le (ev_vc (es ! i)) vc"
proof (unfold vc_le_def, intro allI)
  fix q
  have nl: "resource_of a \<noteq> RLocal"
    and res: "resource_of (ev_op (es ! i)) = resource_of a"
    using cf by (auto simp: conflict_def)
  have exw: "\<exists>k < length es.
      resource_of (ev_op (es ! k)) = resource_of a \<and> is_write (ev_op (es ! k))"
    using i res wr_i by blast
  then have "last_write_index es (resource_of a) \<noteq> None"
    by (simp add: last_write_none_iff)
  then obtain k where lw: "last_write_index es (resource_of a) = Some k"
    by auto
  have lwD: "k < length es \<and>
        (\<forall>j < length es.
           resource_of (ev_op (es ! j)) = resource_of a \<and>
           is_write (ev_op (es ! j)) \<longrightarrow> j \<le> k)"
    using lw last_write_someD by blast
  have k: "k < length es" using lwD by simp
  have ik: "i \<le> k" using lwD i res wr_i by simp
  have wk: "cs_write C (resource_of a) = ev_vc (es ! k)"
    using inv nl lw by (simp add: clock_inv_write)
  have le_k: "ev_vc (es ! i) q \<le> ev_vc (es ! k) q"
  proof (cases "i = k")
    case True then show ?thesis by simp
  next
    case False
    then have ik_lt: "i < k" using ik by simp
    have hb_ik: "hb es i k"
    proof (cases "ev_pid (es ! i) = ev_pid (es ! k)")
      case True
      show ?thesis
      proof (rule hb.hb_po)
        show "i < k" by (rule ik_lt)
        show "k < length es" by (rule k)
        show "ev_pid (es ! i) = ev_pid (es ! k)" by (rule True)
      qed
    next
      case False
      show ?thesis
      proof (rule hb.hb_cf)
        show "i < k" by (rule ik_lt)
        show "k < length es" by (rule k)
        show "ev_pid (es ! i) \<noteq> ev_pid (es ! k)" by (rule False)
        show "conflict (ev_op (es ! i)) (ev_op (es ! k))"
          using res nl wr_i lw last_write_someD by (auto simp: conflict_def)
      qed
    qed
    have "vc_le (ev_vc (es ! i)) (ev_vc (es ! k))"
      by (rule clock_inv_mono[OF inv hb_ik])
    then show ?thesis by (simp add: vc_le_def)
  qed
  show "ev_vc (es ! i) q \<le> vc q"
  proof (cases "q = p")
    case True
    have "ev_vc (es ! i) q \<le> ev_time (es ! i)"
      using inv i by (rule clock_inv_bound)
    moreover have "ev_time (es ! i) = Suc i" by (rule clock_inv_time[OF inv i])
    moreover have "vc p = Suc (length es)"
    proof -
      have "snd (clock_step p a (Suc (length es)) C) p = Suc (length es)"
        by (rule clock_step_time)
      then show ?thesis using step by simp
    qed
    ultimately show ?thesis using True i by simp
  next
    case False
    have "cs_write C (resource_of a) q \<le> vc q"
      by (rule clock_step_ge_write[OF step nl False])
    then show ?thesis using le_k wk by simp
  qed
qed

text \<open>
  Порядок часов транзитивен. Это нужно, чтобы склеивать монотонность
  через промежуточное событие.
\<close>

lemma vc_le_trans:
  "vc_le u v \<Longrightarrow> vc_le v w \<Longrightarrow> vc_le u w"
  unfolding vc_le_def by (meson order_trans)

text \<open>
  Более раннее событие happens-before более поздней записи того же
  нелокального ресурса: либо программный порядок, либо конфликт.
\<close>

lemma hb_old_read_write:
  assumes i: "i < length es" and j: "j < length es" and ij: "i < j"
    and res: "resource_of (ev_op (es ! i)) = resource_of (ev_op (es ! j))"
    and nl: "resource_of (ev_op (es ! i)) \<noteq> RLocal"
    and wr: "is_write (ev_op (es ! j))"
  shows "hb es i j"
proof (cases "ev_pid (es ! i) = ev_pid (es ! j)")
  case True
  show ?thesis
  proof (rule hb.hb_po)
    show "i < j" by (rule ij)
    show "j < length es" by (rule j)
    show "ev_pid (es ! i) = ev_pid (es ! j)" by (rule True)
  qed
next
  case False
  show ?thesis
  proof (rule hb.hb_cf)
    show "i < j" by (rule ij)
    show "j < length es" by (rule j)
    show "ev_pid (es ! i) \<noteq> ev_pid (es ! j)" by (rule False)
    show "conflict (ev_op (es ! i)) (ev_op (es ! j))"
      using res nl wr by (simp add: conflict_def)
  qed
qed

text \<open>
  Если прошлое конфликтующее чтение уже перекрыто более поздней записью
  того же ресурса, монотонность нового шага получается транзитивно через
  эту запись.
\<close>

lemma mono_new_cf_read_easy:
  assumes inv: "clock_inv es C"
    and step: "clock_step p a (Suc (length es)) C = (C', vc)"
    and e_def: "e = VcEvent p a (Suc (length es)) vc"
    and i: "i < length es"
    and pid: "ev_pid (es ! i) \<noteq> p"
    and cf: "conflict (ev_op (es ! i)) a"
    and rd_i: "\<not> is_write (ev_op (es ! i))"
    and easy: "\<exists>j. last_write_index es (resource_of a) = Some j \<and> i < j"
  shows "vc_le (ev_vc (es ! i)) vc"
proof -
  have nl: "resource_of a \<noteq> RLocal"
    and res: "resource_of (ev_op (es ! i)) = resource_of a"
    using cf by (auto simp: conflict_def)
  from easy obtain j where lw: "last_write_index es (resource_of a) = Some j" and ij: "i < j"
    by blast
  have j: "j < length es" and wr_j: "is_write (ev_op (es ! j))"
    and res_j: "resource_of (ev_op (es ! j)) = resource_of a"
    using lw last_write_someD by auto
  have hb_ij: "hb es i j"
    by (rule hb_old_read_write[OF i j ij]) (simp_all add: res res_j nl wr_j)
  have mono_ij: "vc_le (ev_vc (es ! i)) (ev_vc (es ! j))"
    by (rule clock_inv_mono[OF inv hb_ij])
  have mono_j: "vc_le (ev_vc (es ! j)) vc"
  proof (cases "ev_pid (es ! j) = p")
    case True
    show ?thesis by (rule mono_new_po[OF inv step e_def j True])
  next
    case False
    have cf_j: "conflict (ev_op (es ! j)) a"
      using res_j nl wr_j by (simp add: conflict_def)
    show ?thesis by (rule mono_new_cf_write[OF inv step j False cf_j wr_j])
  qed
  show ?thesis by (rule vc_le_trans[OF mono_ij mono_j])
qed

text \<open>
  Если операция — нелокальное чтение, то для процесса \<open>pid\<close> чужая компонента
  часов после шага равна максимуму часов этого процесса и часов последней
  записи ресурса. Утверждение выписано для шага процесса \<open>pid\<close>; посылка
  \<open>clock_step p a t C = (C', vc)\<close> в доказательстве не используется.
  В этой теории лемма дальше не применяется.
\<close>

lemma clock_step_vc_read_other:
  assumes step: "clock_step p a t C = (C', vc)"
    and rd: "\<not> is_write a"
    and nl: "resource_of a \<noteq> RLocal"
    and qp: "q \<noteq> pid"
  shows "snd (clock_step pid a t C) q =
           max (cs_proc C pid q) (cs_write C (resource_of a) q)"
proof -
  have "\<not> is_write a" by (rule rd)
  have vc_q: "snd (clock_step pid a t C) q =
      (if resource_of a = RLocal then cs_proc C pid q
       else if is_write a
       then max (max (cs_proc C pid q) (cs_write C (resource_of a) q))
              (cs_read C (resource_of a) q)
       else max (cs_proc C pid q) (cs_write C (resource_of a) q))"
  proof -
    have step': "clock_step pid a t C = (fst (clock_step pid a t C), snd (clock_step pid a t C))"
      by simp
    show ?thesis by (rule clock_step_vc_other[OF step' qp])
  qed
  show ?thesis using vc_q nl rd by simp
qed

text \<open>
  Структурный инвариант сохраняется одним шагом часов и добавлением
  соответствующего события. Это шаг индукции для \<open>replay_clocks\<close>.
\<close>

lemma clock_struct_snoc:
  assumes inv: "clock_struct es C"
    and step: "clock_step p a (Suc (length es)) C = (C', vc)"
    and e_def: "e = VcEvent p a (Suc (length es)) vc"
  shows "clock_struct (es @ [e]) C'"
  using clock_inv_struct_snoc[OF inv step e_def]
  unfolding clock_struct_def by blast

text \<open>
  При происхождении часов и согласованных временах наблюдение \<open>sees\<close>
  влечёт happens-before. Это семантическое направление без полного инварианта.
\<close>

lemma sees_imp_hb:
  assumes orig: "clock_origin es"
    and times: "\<forall>i < length es. ev_time (es ! i) = Suc i"
    and sees: "sees es j i"
  shows "hb es i j"
proof -
  have ij: "i < j" and j: "j < length es"
    using sees by (simp_all add: sees_def)
  have i: "i < length es" using ij j by simp
  have ge: "ev_vc (es ! j) (ev_pid (es ! i)) \<ge> ev_time (es ! i)"
    using sees by (simp add: sees_def)
  have "i \<le> j \<and> (i < j \<longrightarrow> hb es i j)"
    by (rule clock_knows_origin[OF times orig j i _ ge]) simp
  then show ?thesis using ij by simp
qed

section \<open>Инвариант повтора и характеризация\<close>

text \<open>
  Успешный повтор списка с последним процессом раскладывается на повтор
  префикса и последний шаг: есть следующая разрешённая операция, шаг часов
  даёт конечное состояние, список событий удлиняется одним аннотированным
  событием, а состояние программы — исполнением этой операции.
\<close>

lemma replay_append_event:
  assumes rep: "replay P s C d (u @ [p]) = Some (es, s', C')"
  shows "\<exists>es0 s1 C1 a vc.
      replay P s C d u = Some (es0, s1, C1) \<and>
      next_op P p s1 = Some a \<and>
      enabled_op P p a s1 \<and>
      clock_step p a (Suc (d + length u)) C1 = (C', vc) \<and>
      es = es0 @ [VcEvent p a (Suc (d + length u)) vc] \<and>
      s' = exec_op p a s1"
proof -
  have split: "replay P s C d (u @ [p]) =
      (case replay P s C d u of
         None \<Rightarrow> None
       | Some (es0, s1, C1) \<Rightarrow>
           (case replay P s1 C1 (d + length u) [p] of
              None \<Rightarrow> None
            | Some (es1, s2, C2) \<Rightarrow> Some (es0 @ es1, s2, C2)))"
    by (rule replay_append)
  have pref: "\<exists>es0 s1 C1. replay P s C d u = Some (es0, s1, C1)"
  proof (cases "replay P s C d u")
    case None
    then show ?thesis using rep split by simp
  next
    case (Some triple)
    then show ?thesis by (cases triple) auto
  qed
  then obtain es0 s1 C1 where pre: "replay P s C d u = Some (es0, s1, C1)"
    by blast
  have tail: "replay P s1 C1 (d + length u) [p] =
      (case next_op P p s1 of
         None \<Rightarrow> None
       | Some a \<Rightarrow>
           if \<not> enabled_op P p a s1 then None
           else
             (case clock_step p a (Suc (d + length u)) C1 of
                (C2, vc) \<Rightarrow>
                  Some ([VcEvent p a (Suc (d + length u)) vc],
                        exec_op p a s1, C2)))"
    by (simp split: option.splits prod.splits)
  have nxt: "\<exists>a. next_op P p s1 = Some a"
  proof (cases "next_op P p s1")
    case None
    then have "replay P s1 C1 (d + length u) [p] = None" using tail by simp
    then show ?thesis using rep split pre by simp
  next
    case (Some a)
    then show ?thesis by blast
  qed
  then obtain a where a: "next_op P p s1 = Some a" by blast
  have en: "enabled_op P p a s1"
  proof (rule ccontr)
    assume "\<not> enabled_op P p a s1"
    then have "replay P s1 C1 (d + length u) [p] = None" using tail a by simp
    then show False using rep split pre by simp
  qed
  obtain C2 vc where step: "clock_step p a (Suc (d + length u)) C1 = (C2, vc)"
    by (cases "clock_step p a (Suc (d + length u)) C1") auto
  have tail_some: "replay P s1 C1 (d + length u) [p] =
      Some ([VcEvent p a (Suc (d + length u)) vc], exec_op p a s1, C2)"
    using tail a en step by simp
  have es_eq: "es = es0 @ [VcEvent p a (Suc (d + length u)) vc]"
    and s_eq: "s' = exec_op p a s1"
    and c_eq: "C' = C2"
    using rep split pre tail_some by auto
  show ?thesis
  proof (intro exI conjI)
    show "replay P s C d u = Some (es0, s1, C1)" by (rule pre)
    show "next_op P p s1 = Some a" by (rule a)
    show "enabled_op P p a s1" by (rule en)
    show "clock_step p a (Suc (d + length u)) C1 = (C', vc)"
      using step c_eq by simp
    show "es = es0 @ [VcEvent p a (Suc (d + length u)) vc]" by (rule es_eq)
    show "s' = exec_op p a s1" by (rule s_eq)
  qed
qed

text \<open>
  Успешный повтор с нулевых часов даёт структурный инвариант и происхождение
  часов. Индукция идёт по последнему событию и опирается на сохранение
  обоих свойств шагом.
\<close>

lemma replay_clocks:
  assumes "replay P s clock0 0 w = Some (es, s', C')"
  shows "clock_struct es C' \<and> clock_origin es"
  using assms
proof (induct w arbitrary: es s' C' rule: rev_induct)
  case Nil
  then have "es = []" and "C' = clock0" by auto
  then show ?case using clock_struct_empty clock_origin_empty by simp
next
  case (snoc p u)
  have app: "replay P s clock0 0 (u @ [p]) = Some (es, s', C')"
    using snoc.prems by simp
  obtain es0 s1 C1 a vc where
      pre: "replay P s clock0 0 u = Some (es0, s1, C1)"
    and step: "clock_step p a (Suc (0 + length u)) C1 = (C', vc)"
    and es_eq: "es = es0 @ [VcEvent p a (Suc (0 + length u)) vc]"
    using replay_append_event[OF app] by blast
  have ih: "clock_struct es0 C1 \<and> clock_origin es0"
    using snoc.hyps pre by simp
  have len: "length es0 = length u"
    using replay_length[OF pre] by simp
  have step': "clock_step p a (Suc (length es0)) C1 = (C', vc)"
    using step len by simp
  have e_def: "VcEvent p a (Suc (0 + length u)) vc =
      VcEvent p a (Suc (length es0)) vc"
    using len by simp
  have es_eq': "es = es0 @ [VcEvent p a (Suc (length es0)) vc]"
    using es_eq e_def by simp
  have "clock_struct es C'"
    using clock_struct_snoc[OF _ step'] ih es_eq' by simp
  moreover have "clock_origin es"
    using clock_origin_snoc[OF _ _ step'] ih es_eq' by simp
  ultimately show ?case by simp
qed

text \<open>
  На успешном повторе с нулевых часов наблюдение \<open>sees\<close> влечёт happens-before.
  Это половина характеризации, доступная уже из структурного инварианта
  и происхождения.
\<close>

theorem clocks_see_imp_hb:
  assumes rep: "replay P s clock0 0 w = Some (es, s', C')"
    and sees: "sees es j i"
  shows "hb es i j"
proof -
  have st: "clock_struct es C'" and orig: "clock_origin es"
    using replay_clocks[OF rep] by simp_all
  have times: "\<forall>k < length es. ev_time (es ! k) = Suc k"
  proof (intro allI impI)
    fix k assume k: "k < length es"
    show "ev_time (es ! k) = Suc k" by (rule clock_struct_time[OF st k])
  qed
  show ?thesis by (rule sees_imp_hb[OF orig times sees])
qed

text \<open>Та же импликация для формы \<open>replay0\<close>, которая возвращает только события.\<close>
theorem replay0_see_imp_hb:
  assumes "replay0 P s w = Some es" and "sees es j i"
  shows "hb es i j"
proof -
  have "\<exists>s' C'. replay P s clock0 0 w = Some (es, s', C')"
  proof (cases "replay P s clock0 0 w")
    case None
    then show ?thesis using assms(1) by (simp add: replay0_def)
  next
    case (Some triple)
    then obtain s' C' where "replay P s clock0 0 w = Some (es, s', C')"
      using assms(1) by (cases triple) (auto simp: replay0_def)
    then show ?thesis by blast
  qed
  then obtain s' C' where "replay P s clock0 0 w = Some (es, s', C')"
    by blast
  then show ?thesis using assms(2) by (rule clocks_see_imp_hb)
qed

subsection \<open>Полный инвариант и совпадение sees с hb\<close>

text \<open>
  Часы прошлого конфликтующего чтения другого процесса не превосходят часы
  нового события. Если чтение уже перекрыто записью, работает лёгкий случай.
  Иначе чтение ещё в эпохе, и запись видит его через часы чтения.
\<close>

lemma mono_new_cf_read:
  assumes inv: "clock_inv es C"
    and step: "clock_step p a (Suc (length es)) C = (C', vc)"
    and i: "i < length es"
    and pid: "ev_pid (es ! i) \<noteq> p"
    and cf: "conflict (ev_op (es ! i)) a"
    and rd_i: "\<not> is_write (ev_op (es ! i))"
  shows "vc_le (ev_vc (es ! i)) vc"
proof (cases "\<exists>j. last_write_index es (resource_of a) = Some j \<and> i < j")
  case True
  show ?thesis
    by (rule mono_new_cf_read_easy[OF inv step _ i pid cf rd_i True]) simp
next
  case False
  have nl: "resource_of a \<noteq> RLocal"
    and res: "resource_of (ev_op (es ! i)) = resource_of a"
    and wr_a: "is_write a"
    using cf rd_i by (auto simp: conflict_def)
  have after: "\<forall>j. last_write_index es (resource_of a) = Some j \<longrightarrow> j < i"
  proof (intro allI impI)
    fix j assume lw: "last_write_index es (resource_of a) = Some j"
    have "\<not> i < j" using False lw by blast
    moreover have "i \<noteq> j"
    proof
      assume "i = j"
      then have "is_write (ev_op (es ! i))"
        using lw last_write_someD by simp
      then show False using rd_i by simp
    qed
    ultimately show "j < i" by simp
  qed
  have ep: "epoch_read es (resource_of a) i"
    using i res rd_i after by (simp add: epoch_read_def)
  show ?thesis
    unfolding vc_le_def
  proof (intro allI)
    fix q
    show "ev_vc (es ! i) q \<le> vc q"
    proof (cases "q = p")
      case True
      have "ev_vc (es ! i) q \<le> ev_time (es ! i)"
        by (rule clock_inv_bound[OF inv i])
      moreover have "ev_time (es ! i) = Suc i"
        by (rule clock_inv_time[OF inv i])
      moreover have "vc p = Suc (length es)"
      proof -
        have "snd (clock_step p a (Suc (length es)) C) p = Suc (length es)"
          by (rule clock_step_time)
        then show ?thesis using step by simp
      qed
      ultimately show ?thesis using True i by simp
    next
      case False
      have "ev_vc (es ! i) q \<le> last_read_clock es (resource_of a) q"
        by (rule last_read_clock_ge[OF ep])
      moreover have "cs_read C (resource_of a) = last_read_clock es (resource_of a)"
        using inv nl by (rule clock_inv_read)
      moreover have "cs_read C (resource_of a) q \<le> vc q"
        by (rule clock_step_ge_read[OF step nl wr_a False])
      ultimately show ?thesis by simp
    qed
  qed
qed

text \<open>
  Если прошлое событие связано с новым напрямую, его часы не превосходят
  часы нового события. Разбор идёт по программному порядку, записи и чтению.
\<close>

lemma mono_new_direct:
  assumes inv: "clock_inv es C"
    and step: "clock_step p a (Suc (length es)) C = (C', vc)"
    and e_def: "e = VcEvent p a (Suc (length es)) vc"
    and i: "i < length es"
    and direct: "ev_pid (es ! i) = p \<or> conflict (ev_op (es ! i)) a"
  shows "vc_le (ev_vc (es ! i)) vc"
proof (cases "ev_pid (es ! i) = p")
  case True
  show ?thesis by (rule mono_new_po[OF inv step e_def i True])
next
  case False
  then have cf: "conflict (ev_op (es ! i)) a" using direct by simp
  show ?thesis
  proof (cases "is_write (ev_op (es ! i))")
    case True
    show ?thesis by (rule mono_new_cf_write[OF inv step i False cf True])
  next
    case rd: False
    show ?thesis by (rule mono_new_cf_read[OF inv step i False cf rd])
  qed
qed

text \<open>
  При полном инварианте happens-before прошлого события к новому влечёт,
  что новое событие его видит. Прямая связь закрывается сразу. Иначе есть
  промежуточное событие с прямой связью: новое видит его, а монотонность
  переносит наблюдение на исходное прошлое событие.
\<close>

lemma hb_new_imp_sees:
  assumes inv: "clock_inv es C"
    and step: "clock_step p a (Suc (length es)) C = (C', vc)"
    and e_def: "e = VcEvent p a (Suc (length es)) vc"
    and i: "i < length es"
    and hb: "hb (es @ [e]) i (length es)"
  shows "sees (es @ [e]) (length es) i"
proof -
  have split: "ev_pid (es ! i) = p \<or>
      conflict (ev_op (es ! i)) a \<or>
      (\<exists>j < length es. hb es i j \<and>
         (ev_pid (es ! j) = p \<or> conflict (ev_op (es ! j)) a))"
    using hb_snoc_into_last[OF hb i] e_def by simp
  show ?thesis
  proof (cases "ev_pid (es ! i) = p \<or> conflict (ev_op (es ! i)) a")
    case True
    show ?thesis by (rule hb_new_imp_sees_direct[OF inv step e_def i hb True])
  next
    case False
    then obtain j where j: "j < length es" and hb_ij: "hb es i j"
      and direct_j: "ev_pid (es ! j) = p \<or> conflict (ev_op (es ! j)) a"
      using split by blast
    have ij: "i < j" using hb_ij hb_bounds by simp
    have sees_j: "sees (es @ [e]) (length es) j"
    proof -
      have hb_j: "hb (es @ [e]) j (length es)"
      proof (cases "ev_pid (es ! j) = p")
        case True
        show ?thesis by (rule hb_snoc_po_last[OF j]) (simp add: e_def True)
      next
        case False
        then have cfj: "conflict (ev_op (es ! j)) a" using direct_j by simp
        show ?thesis
        proof (rule hb_snoc_cf_last)
          show "j < length es" by (rule j)
          show "ev_pid (es ! j) \<noteq> ev_pid e" using False e_def by simp
          show "conflict (ev_op (es ! j)) (ev_op e)" using cfj e_def by simp
        qed
      qed
      show ?thesis by (rule hb_new_imp_sees_direct[OF inv step e_def j hb_j direct_j])
    qed
    have mono_j: "vc_le (ev_vc (es ! j)) vc"
      by (rule mono_new_direct[OF inv step e_def j direct_j])
    show ?thesis
    proof (cases "ev_pid (es ! i) = ev_pid (es ! j)")
      case True
      have "vc (ev_pid (es ! j)) \<ge> ev_time (es ! j)"
        using sees_j j e_def by (simp add: sees_def nth_append)
      moreover have "ev_time (es ! j) = Suc j" by (rule clock_inv_time[OF inv j])
      moreover have "ev_time (es ! i) = Suc i" by (rule clock_inv_time[OF inv i])
      ultimately have "vc (ev_pid (es ! i)) \<ge> ev_time (es ! i)"
        using True ij by simp
      then show ?thesis
        unfolding sees_def using i e_def by (simp add: nth_append)
    next
      case False
      have sees_ij: "sees es j i"
        using clock_inv_sees[OF inv i j ij] hb_ij by simp
      have "ev_vc (es ! j) (ev_pid (es ! i)) \<ge> ev_time (es ! i)"
        using sees_ij by (simp add: sees_def)
      moreover have "ev_vc (es ! j) (ev_pid (es ! i)) \<le> vc (ev_pid (es ! i))"
        using mono_j by (simp add: vc_le_def)
      ultimately have "vc (ev_pid (es ! i)) \<ge> ev_time (es ! i)" by simp
      then show ?thesis
        unfolding sees_def using i e_def by (simp add: nth_append)
    qed
  qed
qed

text \<open>
  Если выполнены происхождение, согласованность времён и собственных
  компонент, и совпадение \<open>sees\<close> с \<open>hb\<close>, то happens-before влечёт порядок
  часов. Ненулевая компонента раннего события происходит из события,
  которое позднее видит, поэтому та же компонента не меньше.
\<close>

lemma mono_from_origin_sees:
  assumes orig: "clock_origin es"
    and times: "\<forall>k < length es. ev_time (es ! k) = Suc k"
    and pidc: "\<forall>k < length es. ev_vc (es ! k) (ev_pid (es ! k)) = ev_time (es ! k)"
    and sees_hb: "\<forall>i j. i < length es \<longrightarrow> j < length es \<longrightarrow> i < j \<longrightarrow> (sees es j i \<longleftrightarrow> hb es i j)"
    and hb: "hb es i j"
  shows "vc_le (ev_vc (es ! i)) (ev_vc (es ! j))"
proof (unfold vc_le_def, intro allI)
  fix q
  have bounds: "i < j \<and> j < length es" using hb hb_bounds by simp
  have i: "i < length es" using bounds by simp
  have j: "j < length es" using bounds by simp
  have orig_i: "ev_vc (es ! i) q = 0 \<or>
      (\<exists>m. m < length es \<and> m \<le> i \<and> ev_pid (es ! m) = q \<and>
           ev_time (es ! m) = ev_vc (es ! i) q \<and> (m = i \<or> hb es m i))"
    using orig i unfolding clock_origin_def by blast
  show "ev_vc (es ! i) q \<le> ev_vc (es ! j) q"
  proof (cases "ev_vc (es ! i) q = 0")
    case True then show ?thesis by simp
  next
    case False
    have exm: "\<exists>m. m < length es \<and> m \<le> i \<and> ev_pid (es ! m) = q \<and>
        ev_time (es ! m) = ev_vc (es ! i) q \<and> (m = i \<or> hb es m i)"
      using orig_i False by blast
    then obtain m where m: "m < length es" and mi: "m \<le> i"
      and pidm: "ev_pid (es ! m) = q"
      and tm: "ev_time (es ! m) = ev_vc (es ! i) q"
      and hm: "m = i \<or> hb es m i"
      by blast
    have hb_mj: "hb es m j"
    proof (cases "m = i")
      case True then show ?thesis using hb by simp
    next
      case False
      then have "hb es m i" using hm by simp
      then show ?thesis by (rule hb.hb_tr[OF _ hb])
    qed
    have mj: "m < j" using hb_mj hb_bounds by simp
    have "sees es j m"
      using sees_hb m j mj hb_mj by blast
    then have "ev_vc (es ! j) (ev_pid (es ! m)) \<ge> ev_time (es ! m)"
      by (simp add: sees_def)
    then show ?thesis using pidm tm by simp
  qed
qed

text \<open>
  Полный инвариант и происхождение сохраняются одним шагом. Структура
  берётся из \<open>clock_struct_snoc\<close>. Для старых пар \<open>sees\<close> и \<open>hb\<close> не меняются.
  Для пар с новым событием оба направления доказаны отдельно. Монотонность
  затем следует из происхождения и уже установленного совпадения.
\<close>

lemma clock_inv_snoc:
  assumes inv: "clock_inv es C"
    and orig: "clock_origin es"
    and step: "clock_step p a (Suc (length es)) C = (C', vc)"
    and e_def: "e = VcEvent p a (Suc (length es)) vc"
  shows "clock_inv (es @ [e]) C'"
proof -
  have st: "clock_struct es C" by (rule clock_inv_imp_struct[OF inv])
  have st': "clock_struct (es @ [e]) C'"
    by (rule clock_struct_snoc[OF st step e_def])
  have orig': "clock_origin (es @ [e])"
    by (rule clock_origin_snoc[OF st orig step e_def])
  have times': "\<forall>k < length (es @ [e]). ev_time ((es @ [e]) ! k) = Suc k"
  proof (intro allI impI)
    fix k assume k: "k < length (es @ [e])"
    show "ev_time ((es @ [e]) ! k) = Suc k" by (rule clock_struct_time[OF st' k])
  qed
  have sees_hb':
    "\<forall>i j. i < length (es @ [e]) \<longrightarrow> j < length (es @ [e]) \<longrightarrow> i < j \<longrightarrow>
        (sees (es @ [e]) j i \<longleftrightarrow> hb (es @ [e]) i j)"
  proof (intro allI impI)
    fix i j
    assume i: "i < length (es @ [e])" and j: "j < length (es @ [e])" and ij: "i < j"
    show "sees (es @ [e]) j i \<longleftrightarrow> hb (es @ [e]) i j"
    proof (cases "j < length es")
      case True
      then have i_old: "i < length es" using ij by simp
      have "sees (es @ [e]) j i \<longleftrightarrow> sees es j i"
        by (rule sees_snoc_old[OF i_old True])
      moreover have "sees es j i \<longleftrightarrow> hb es i j"
        by (rule clock_inv_sees[OF inv i_old True ij])
      moreover have "hb (es @ [e]) i j \<longleftrightarrow> hb es i j"
        by (rule hb_snoc_same[OF i_old True])
      ultimately show ?thesis by simp
    next
      case False
      then have jn: "j = length es" using j by simp
      have i_old: "i < length es" using ij jn by simp
      show ?thesis
      proof
        assume "sees (es @ [e]) j i"
        then have "sees (es @ [e]) (length es) i" using jn by simp
        then show "hb (es @ [e]) i j"
          using sees_snoc_imp_hb[OF times' orig' i_old] jn by simp
      next
        assume "hb (es @ [e]) i j"
        then have "hb (es @ [e]) i (length es)" using jn by simp
        then show "sees (es @ [e]) j i"
          using hb_new_imp_sees[OF inv step e_def i_old] jn by simp
      qed
    qed
  qed
  have mono': "\<forall>i j. hb (es @ [e]) i j \<longrightarrow>
      vc_le (ev_vc ((es @ [e]) ! i)) (ev_vc ((es @ [e]) ! j))"
  proof (intro allI impI)
    fix i j assume hb: "hb (es @ [e]) i j"
    have pidc: "\<forall>k < length (es @ [e]).
        ev_vc ((es @ [e]) ! k) (ev_pid ((es @ [e]) ! k)) =
        ev_time ((es @ [e]) ! k)"
    proof (intro allI impI)
      fix k assume k: "k < length (es @ [e])"
      show "ev_vc ((es @ [e]) ! k) (ev_pid ((es @ [e]) ! k)) =
            ev_time ((es @ [e]) ! k)"
        by (rule clock_struct_pid[OF st' k])
    qed
    show "vc_le (ev_vc ((es @ [e]) ! i)) (ev_vc ((es @ [e]) ! j))"
      by (rule mono_from_origin_sees[OF orig' times' pidc sees_hb' hb])
  qed
  show ?thesis
    using st' sees_hb' mono' unfolding clock_struct_def clock_inv_def by blast
qed

text \<open>
  Успешный повтор с нулевых часов даёт полный инвариант и происхождение.
  Индукция по последнему событию использует \<open>clock_inv_snoc\<close>.
\<close>

lemma replay_clock_inv:
  assumes "replay P s clock0 0 w = Some (es, s', C')"
  shows "clock_inv es C' \<and> clock_origin es"
  using assms
proof (induct w arbitrary: es s' C' rule: rev_induct)
  case Nil
  then have "es = []" and "C' = clock0" by auto
  then show ?case using clock_inv_empty clock_origin_empty by simp
next
  case (snoc p u)
  have app: "replay P s clock0 0 (u @ [p]) = Some (es, s', C')"
    using snoc.prems by simp
  obtain es0 s1 C1 a vc where
      pre: "replay P s clock0 0 u = Some (es0, s1, C1)"
    and step: "clock_step p a (Suc (0 + length u)) C1 = (C', vc)"
    and es_eq: "es = es0 @ [VcEvent p a (Suc (0 + length u)) vc]"
    using replay_append_event[OF app] by blast
  have ih: "clock_inv es0 C1 \<and> clock_origin es0"
    using snoc.hyps pre by simp
  have len: "length es0 = length u"
    using replay_length[OF pre] by simp
  have step': "clock_step p a (Suc (length es0)) C1 = (C', vc)"
    using step len by simp
  have es_eq': "es = es0 @ [VcEvent p a (Suc (length es0)) vc]"
    using es_eq len by simp
  have "clock_inv es C'"
    using clock_inv_snoc[OF _ _ step'] ih es_eq' by simp
  moreover have "clock_origin es"
  proof -
    have "clock_struct es0 C1" using ih by (simp add: clock_inv_imp_struct)
    moreover have "clock_origin es0" using ih by simp
    ultimately show ?thesis
      using clock_origin_snoc[OF _ _ step'] es_eq' by simp
  qed
  ultimately show ?case by simp
qed

text \<open>
  На успешном повторе с нулевых часов для любой пары событий наблюдение
  по часам совпадает с happens-before. Это основной результат теории:
  векторные часы решают happens-before.
\<close>

theorem clocks_characterize_hb:
  assumes rep: "replay P s clock0 0 w = Some (es, s', C')"
    and i: "i < length es" and j: "j < length es" and ij: "i < j"
  shows "sees es j i \<longleftrightarrow> hb es i j"
proof -
  have inv: "clock_inv es C'" using replay_clock_inv[OF rep] by simp
  show ?thesis by (rule clock_inv_sees[OF inv i j ij])
qed

text \<open>
  Та же характеризация для формы \<open>replay0\<close>. Ею пользуются определения
  гонок и последовательностей разворота в теории DPOR.
\<close>

theorem replay0_clocks_characterize_hb:
  assumes r0: "replay0 P s w = Some es"
    and i: "i < length es" and j: "j < length es" and ij: "i < j"
  shows "sees es j i \<longleftrightarrow> hb es i j"
proof -
  have "\<exists>s' C'. replay P s clock0 0 w = Some (es, s', C')"
  proof (cases "replay P s clock0 0 w")
    case None
    then show ?thesis using r0 by (simp add: replay0_def)
  next
    case (Some triple)
    then obtain s' C' where "replay P s clock0 0 w = Some (es, s', C')"
      using r0 by (cases triple) (auto simp: replay0_def)
    then show ?thesis by blast
  qed
  then obtain s' C' where "replay P s clock0 0 w = Some (es, s', C')"
    by blast
  then show ?thesis by (rule clocks_characterize_hb[OF _ i j ij])
qed

text \<open>
  The same execution that lost happens-before when reads stored only
  timestamps now records the first write in the clock of the last write:
  process 0 writes \<open>y\<close>, process 1 reads \<open>y\<close> and then \<open>x\<close>, and process 2
  writes \<open>x\<close>.
\<close>

section \<open>Пример закрытого разрыва часов\<close>

text \<open>
  Пример из трёх процессов. Процесс 0 пишет переменную 1. Процесс 1
  читает переменную 1, затем переменную 0. Процесс 2 пишет переменную 0.
  На исполнении \<open>[0, 1, 1, 2]\<close> первая запись happens-before последней
  через чтение и программный порядок. Часы должны это увидеть.
\<close>

definition prog_clock_gap :: program where
  "prog_clock_gap =
     \<lparr> n_procs = 3,
       n_vars = 2,
       n_regs = 1,
       n_mutexes = 0,
       code = (\<lambda>p. if p = 0 then [WriteConst 1 1]
                   else if p = 1 then [Read 1 0, Read 0 0]
                   else if p = 2 then [WriteConst 0 1]
                   else []) \<rparr>"

text \<open>Повтор примера успешен. Это проверяется вычислением.\<close>
lemma prog_clock_gap_replay:
  "replay prog_clock_gap initial_state clock0 0 [0, 1, 1, 2] \<noteq> None"
  by eval

text \<open>
  Успешный повтор примера даёт четыре события с указанными процессами,
  операциями и временем первой записи. Кроме того, часы последней записи
  в компоненте процесса 0 не меньше 1: сведения о первой записи дошли
  через чтение процесса 1.
\<close>

lemma prog_clock_gap_events:
  obtains es s C where
    "replay prog_clock_gap initial_state clock0 0 [0, 1, 1, 2] = Some (es, s, C)" and
    "length es = 4" and
    "ev_pid (es ! 0) = 0" and "ev_pid (es ! 1) = 1" and
    "ev_pid (es ! 2) = 1" and "ev_pid (es ! 3) = 2" and
    "ev_op (es ! 0) = WriteConst 1 1" and
    "ev_op (es ! 1) = Read 1 0" and
    "ev_op (es ! 2) = Read 0 0" and
    "ev_op (es ! 3) = WriteConst 0 1" and
    "ev_time (es ! 0) = 1" and
    "ev_vc (es ! 3) 0 \<ge> 1"
proof -
  have some: "replay prog_clock_gap initial_state clock0 0 [0, 1, 1, 2] \<noteq> None"
    by (rule prog_clock_gap_replay)
  then obtain es s C where
      rep: "replay prog_clock_gap initial_state clock0 0 [0, 1, 1, 2] = Some (es, s, C)"
    by auto
  have len: "length es = 4"
    using replay_length[OF rep] by simp
  have closed:
    "(case replay prog_clock_gap initial_state clock0 0 [0, 1, 1, 2] of
        None \<Rightarrow> False
      | Some (es, _, _) \<Rightarrow>
          ev_pid (es ! 0) = 0 \<and> ev_pid (es ! 1) = 1 \<and>
          ev_pid (es ! 2) = 1 \<and> ev_pid (es ! 3) = 2 \<and>
          ev_op (es ! 0) = WriteConst 1 1 \<and>
          ev_op (es ! 1) = Read 1 0 \<and>
          ev_op (es ! 2) = Read 0 0 \<and>
          ev_op (es ! 3) = WriteConst 0 1 \<and>
          ev_time (es ! 0) = 1 \<and>
          ev_vc (es ! 3) 0 \<ge> 1)"
    by eval
  have p0: "ev_pid (es ! 0) = 0" and p1: "ev_pid (es ! 1) = 1"
    and p2: "ev_pid (es ! 2) = 1" and p3: "ev_pid (es ! 3) = 2"
    and o0: "ev_op (es ! 0) = WriteConst 1 1"
    and o1: "ev_op (es ! 1) = Read 1 0"
    and o2: "ev_op (es ! 2) = Read 0 0"
    and o3: "ev_op (es ! 3) = WriteConst 0 1"
    and t0: "ev_time (es ! 0) = 1"
    and vc: "ev_vc (es ! 3) 0 \<ge> 1"
    using closed rep by simp_all
  show ?thesis
    by (rule that[OF rep len p0 p1 p2 p3 o0 o1 o2 o3 t0 vc])
qed

text \<open>
  На исполнении примера первая запись happens-before последней, и часы
  это наблюдают. Пример показывает, что хранение полных часов чтения
  закрывает разрыв, который возник бы, если бы чтения оставляли только
  отметки времени.
\<close>

theorem clocks_gap_closed:
  "\<exists>es. replay0 prog_clock_gap initial_state [0, 1, 1, 2] = Some es \<and>
        hb es 0 3 \<and> sees es 3 0"
proof -
  obtain es s C where
      rep: "replay prog_clock_gap initial_state clock0 0 [0, 1, 1, 2] = Some (es, s, C)"
    and len: "length es = 4"
    and p0: "ev_pid (es ! 0) = 0" and p1: "ev_pid (es ! 1) = 1"
    and p2: "ev_pid (es ! 2) = 1" and p3: "ev_pid (es ! 3) = 2"
    and o0: "ev_op (es ! 0) = WriteConst 1 1"
    and o1: "ev_op (es ! 1) = Read 1 0"
    and o2: "ev_op (es ! 2) = Read 0 0"
    and o3: "ev_op (es ! 3) = WriteConst 0 1"
    and t0: "ev_time (es ! 0) = 1"
    and vc: "ev_vc (es ! 3) 0 \<ge> 1"
    by (rule prog_clock_gap_events)
  have hb01: "hb es 0 1"
  proof (rule hb.hb_cf)
    show "0 < (1::nat)" by simp
    show "1 < length es" using len by simp
    show "ev_pid (es ! 0) \<noteq> ev_pid (es ! 1)" using p0 p1 by simp
    show "conflict (ev_op (es ! 0)) (ev_op (es ! 1))"
      using o0 o1 by (simp add: conflict_def)
  qed
  have hb12: "hb es 1 2"
  proof (rule hb.hb_po)
    show "1 < (2::nat)" by simp
    show "2 < length es" using len by simp
    show "ev_pid (es ! 1) = ev_pid (es ! 2)" using p1 p2 by simp
  qed
  have hb02: "hb es 0 2" by (rule hb.hb_tr[OF hb01 hb12])
  have hb23: "hb es 2 3"
  proof (rule hb.hb_cf)
    show "2 < (3::nat)" by simp
    show "3 < length es" using len by simp
    show "ev_pid (es ! 2) \<noteq> ev_pid (es ! 3)" using p2 p3 by simp
    show "conflict (ev_op (es ! 2)) (ev_op (es ! 3))"
      using o2 o3 by (simp add: conflict_def)
  qed
  have hb03: "hb es 0 3" by (rule hb.hb_tr[OF hb02 hb23])
  have see: "sees es 3 0"
    unfolding sees_def using len p0 t0 vc by simp
  have r0: "replay0 prog_clock_gap initial_state [0, 1, 1, 2] = Some es"
    using rep by (simp add: replay0_def)
  show ?thesis using r0 hb03 see by blast
qed

end
