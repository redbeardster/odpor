theory Opdr_Independence
  imports Opdr_Semantics
begin

text \<open>
  Independence follows the SC rule of \<open>dependent\<close> in the implementation:
  two steps of different processes are independent unless they touch the
  same non-local resource and at least one of them writes.
\<close>

text \<open>
  Теория определяет конфликт и независимость шагов SC и доказывает ромб:
  независимые разрешённые шаги разных процессов можно исполнить в любом
  порядке и получить одно состояние. Это основание перестановки соседних
  шагов в классах Мазуркевича.
\<close>

text \<open>
  \<open>conflict\<close>: две операции конфликтуют, если обе обращаются к одному
  нелокальному ресурсу и хотя бы одна пишет. Это то же правило, что
  \<open>dependent\<close> в проверщике. Формальный happens-before следует этому
  конфликту, включая освобождение мьютекса.
\<close>
definition conflict :: "op \<Rightarrow> op \<Rightarrow> bool" where
  "conflict a b \<longleftrightarrow>
     resource_of a \<noteq> RLocal \<and>
     resource_of b \<noteq> RLocal \<and>
     resource_of a = resource_of b \<and>
     (is_write a \<or> is_write b)"

text \<open>
  Операции независимы, когда они не конфликтуют. Два чтения одной ячейки
  независимы; чтение и запись одной ячейки зависимы.
\<close>
definition independent_ops :: "op \<Rightarrow> op \<Rightarrow> bool" where
  "independent_ops a b \<longleftrightarrow> \<not> conflict a b"

text \<open>
  Шаги независимы, если процессы различны и операции независимы. Шаги
  одного процесса всегда упорядочены программой и независимыми не считаются.
\<close>
definition independent_steps :: "pid \<Rightarrow> op \<Rightarrow> pid \<Rightarrow> op \<Rightarrow> bool" where
  "independent_steps p a q b \<longleftrightarrow> p \<noteq> q \<and> independent_ops a b"

text \<open>Конфликт симметричен: порядок операций в паре не важен.\<close>
lemma conflict_sym:
  "conflict a b \<Longrightarrow> conflict b a"
  by (auto simp: conflict_def)

text \<open>Независимость операций симметрична.\<close>
lemma independent_ops_sym:
  "independent_ops a b \<Longrightarrow> independent_ops b a"
  by (auto simp: independent_ops_def dest: conflict_sym)

text \<open>Независимость шагов симметрична.\<close>
lemma independent_steps_sym:
  "independent_steps p a q b \<Longrightarrow> independent_steps q b p a"
  by (auto simp: independent_steps_def dest: independent_ops_sym)

text \<open>Локальная операция независима от любой другой.\<close>
lemma independent_ops_local_left:
  "resource_of a = RLocal \<Longrightarrow> independent_ops a b"
  by (auto simp: independent_ops_def conflict_def)

text \<open>То же, если локальна правая операция.\<close>
lemma independent_ops_local_right:
  "resource_of b = RLocal \<Longrightarrow> independent_ops a b"
  by (auto simp: independent_ops_def conflict_def)

text \<open>Операции над разными ресурсами независимы.\<close>
lemma independent_ops_diff_resource:
  "resource_of a \<noteq> resource_of b \<Longrightarrow> independent_ops a b"
  by (auto simp: independent_ops_def conflict_def)

text \<open>Две операции, которые не пишут, независимы даже при общем ресурсе.\<close>
lemma independent_ops_reads:
  "\<not> is_write a \<Longrightarrow> \<not> is_write b \<Longrightarrow> independent_ops a b"
  by (auto simp: independent_ops_def conflict_def)

text \<open>
  Шаг одного процесса не меняет следующую операцию другого процесса:
  счётчик команд соседа сохраняется.
\<close>
lemma next_op_frame:
  assumes "q \<noteq> p"
  shows "next_op P q (exec_op p a s) = next_op P q s"
  using assms by (simp add: next_op_def exec_frame_pc)

text \<open>
  Если операции независимы и вторая обращается к мьютексу, первая этот
  мьютекс не трогает. Иначе захват или освобождение конфликтовали бы.
\<close>
lemma independent_mutex_untouched:
  assumes "independent_ops a b"
    and "resource_of b = RMutex m"
  shows "resource_of a \<noteq> RMutex m"
proof
  assume "resource_of a = RMutex m"
  have "is_write b"
    using assms(2) by (cases b) auto
  then have "conflict a b"
    using assms(2) \<open>resource_of a = RMutex m\<close>
    by (simp add: conflict_def)
  with assms(1) show False
    by (simp add: independent_ops_def)
qed

text \<open>
  Независимый шаг сохраняет разрешённость операции соседа. Для \<open>Lock\<close> и
  \<open>Unlock\<close> это следует из того, что независимый шаг не меняет владельца
  чужого мьютекса.
\<close>
lemma enabled_op_frame:
  assumes "independent_ops a b"
    and "enabled_op P q b s"
  shows "enabled_op P q b (exec_op p a s)"
proof (cases b)
  case (Lock m)
  have "enabled_op P q (Lock m) s"
    using assms(2) Lock by simp
  then have "owner_of s m = None"
    by simp
  have "resource_of a \<noteq> RMutex m"
    using assms(1) Lock independent_mutex_untouched by simp
  then have "owner_of (exec_op p a s) m = None"
    using \<open>owner_of s m = None\<close> by (simp add: exec_frame_owner)
  with Lock \<open>enabled_op P q (Lock m) s\<close> show ?thesis
    by simp
next
  case (Unlock m)
  have "enabled_op P q (Unlock m) s"
    using assms(2) Unlock by simp
  then have "owner_of s m = Some q"
    by simp
  have "resource_of a \<noteq> RMutex m"
    using assms(1) Unlock independent_mutex_untouched by simp
  then have "owner_of (exec_op p a s) m = Some q"
    using \<open>owner_of s m = Some q\<close> by (simp add: exec_frame_owner)
  with Unlock \<open>enabled_op P q (Unlock m) s\<close> show ?thesis
    by simp
next
  case (Read x r)
  then show ?thesis using assms(2) by simp
next
  case (WriteConst x v)
  then show ?thesis using assms(2) by simp
next
  case (WriteRegAdd x r d)
  then show ?thesis using assms(2) by simp
next
  case (Cas x e n r)
  then show ?thesis using assms(2) by simp
next
  case (JumpIfZero r t)
  then show ?thesis using assms(2) by simp
next
  case Fence
  then show ?thesis using assms(2) by simp
qed

text \<open>
  Независимый шаг сохраняет разрешённость другого процесса: сохраняются и
  следующая операция, и условие её исполнения.
\<close>
lemma enabled_frame:
  assumes "q \<noteq> p"
    and "independent_ops a b"
    and "next_op P p s = Some a"
    and "next_op P q s = Some b"
    and "enabled P q s"
  shows "enabled P q (exec_op p a s)"
proof -
  have en: "enabled_op P q b s" using assms(4,5) by (simp add: enabled_def)
  have "enabled_op P q b (exec_op p a s)"
    using assms(2) en by (rule enabled_op_frame)
  moreover have "next_op P q (exec_op p a s) = Some b"
    using assms(1,4) by (simp add: next_op_frame)
  ultimately show ?thesis by (simp add: enabled_def)
qed

text \<open>
  Если операция независима от чтения ячейки, она не меняет эту ячейку.
  Иначе чтение увидело бы другое значение после перестановки.
\<close>
lemma exec_read_mem_stable:
  assumes "independent_ops a (Read x r)"
  shows "mem_of (exec_op p a s) x = mem_of s x"
proof (cases "resource_of a = RMem x")
  case True
  have "resource_of (Read x r) = RMem x" by simp
  have "\<not> is_write (Read x r)" by simp
  have "\<not> is_write a"
  proof
    assume "is_write a"
    then have "conflict a (Read x r)"
      using True by (simp add: conflict_def)
    with assms show False by (simp add: independent_ops_def)
  qed
  then show ?thesis using True by (cases a) (auto split: if_splits)
next
  case False
  then show ?thesis by (rule exec_frame_mem)
qed

text \<open>
  Состояния равны, если совпадают все четыре поля. Лемма используется в
  доказательстве коммутативности независимых шагов.
\<close>
lemma state_eqI:
  assumes "pc_of s = pc_of t"
    and "mem_of s = mem_of t"
    and "reg_of s = reg_of t"
    and "owner_of s = owner_of t"
  shows "s = t"
  using assms by (cases s; cases t) simp

text \<open>
  Регистр исполняющего процесса меняют только \<open>Read\<close> и \<open>Cas\<close>. Остальные
  операции оставляют регистры этого процесса прежними.
\<close>
lemma exec_reg_self:
  "reg_of (exec_op p a s) p r =
     (case a of
        Read x r' \<Rightarrow> if r = r' then mem_of s x else reg_of s p r
      | Cas x e n r' \<Rightarrow> if r = r' then (if mem_of s x = e then 1 else 0) else reg_of s p r
      | _ \<Rightarrow> reg_of s p r)"
  by (cases a) (simp_all split: if_splits)

text \<open>
  Счётчик команд исполняющего процесса обычно растёт на единицу.
  \<open>JumpIfZero\<close> может поставить его в цель перехода.
\<close>
lemma exec_pc_self:
  "pc_of (exec_op p a s) p =
     (case a of
        JumpIfZero r t \<Rightarrow> if reg_of s p r = 0 then t else Suc (pc_of s p)
      | _ \<Rightarrow> Suc (pc_of s p))"
  by (cases a) simp_all

text \<open>
  Независимые операции разных процессов коммутируют: оба порядка исполнения
  дают одно состояние. Доказательство сравнивает счётчики, память, регистры
  и владельцев мьютексов.
\<close>
lemma commute_independent_ops:
  assumes pq: "p \<noteq> q"
    and ind: "independent_ops a b"
  shows "exec_op q b (exec_op p a s) = exec_op p a (exec_op q b s)"
proof (rule state_eqI)
  let ?L = "exec_op q b (exec_op p a s)"
  let ?R = "exec_op p a (exec_op q b s)"
  have pcL: "pc_of ?L =
      (pc_of s)(p := pc_of (exec_op p a s) p, q := pc_of (exec_op q b s) q)"
  proof -
    have "pc_of ?L = (pc_of (exec_op p a s))(q := pc_of (exec_op q b (exec_op p a s)) q)"
      by (rule ext) (simp add: exec_frame_pc pq exec_pc_self)
    also have "\<dots> = (pc_of (exec_op p a s))(q := pc_of (exec_op q b s) q)"
      using pq by (cases b) (simp_all add: exec_pc_self exec_frame_reg exec_frame_pc)
    also have "\<dots> = (pc_of s)(p := pc_of (exec_op p a s) p, q := pc_of (exec_op q b s) q)"
      by (rule ext) (simp add: exec_frame_pc pq)
    finally show ?thesis .
  qed
  have pcR: "pc_of ?R =
      (pc_of s)(q := pc_of (exec_op q b s) q, p := pc_of (exec_op p a s) p)"
  proof -
    have "pc_of ?R = (pc_of (exec_op q b s))(p := pc_of (exec_op p a (exec_op q b s)) p)"
      by (rule ext) (simp add: exec_frame_pc pq exec_pc_self)
    also have "\<dots> = (pc_of (exec_op q b s))(p := pc_of (exec_op p a s) p)"
      using pq by (cases a) (simp_all add: exec_pc_self exec_frame_reg exec_frame_pc)
    also have "\<dots> = (pc_of s)(q := pc_of (exec_op q b s) q, p := pc_of (exec_op p a s) p)"
      by (rule ext) (simp add: exec_frame_pc pq)
    finally show ?thesis .
  qed
  show "pc_of ?L = pc_of ?R"
    using pcL pcR pq by (simp add: fun_upd_twist)
next
  let ?L = "exec_op q b (exec_op p a s)"
  let ?R = "exec_op p a (exec_op q b s)"
  show "mem_of ?L = mem_of ?R"
  proof (cases "is_write a")
    case a_read: False
    show ?thesis
    proof (cases "is_write b")
      case False
      then have "mem_of (exec_op p a s) = mem_of s" using a_read by (cases a) (simp_all split: if_splits)
      moreover have "mem_of (exec_op q b s) = mem_of s" using False by (cases b) (simp_all split: if_splits)
      moreover have "mem_of ?L = mem_of (exec_op p a s)" using False by (cases b) (simp_all split: if_splits)
      moreover have "mem_of ?R = mem_of (exec_op q b s)" using a_read by (cases a) (simp_all split: if_splits)
      ultimately show ?thesis by simp
    next
      case True
      have "mem_of (exec_op p a s) = mem_of s" using a_read by (cases a) (simp_all split: if_splits)
      have "mem_of ?R = mem_of (exec_op q b s)"
        using a_read by (cases a) (simp_all split: if_splits)
      have "mem_of ?L = mem_of (exec_op q b (exec_op p a s))" by simp
      moreover have "mem_of (exec_op q b (exec_op p a s)) = mem_of (exec_op q b s)"
      proof (cases b)
        case (Read x r)
        then show ?thesis using a_read \<open>mem_of (exec_op p a s) = mem_of s\<close> by simp
      next
        case (WriteConst x v)
        then show ?thesis using \<open>mem_of (exec_op p a s) = mem_of s\<close> by simp
      next
        case (WriteRegAdd x r d)
        then show ?thesis
          using pq \<open>mem_of (exec_op p a s) = mem_of s\<close>
          by (simp add: exec_frame_reg)
      next
        case (Cas x e n r)
        have "mem_of (exec_op p a s) x = mem_of s x"
          using \<open>mem_of (exec_op p a s) = mem_of s\<close> by simp
        then show ?thesis using Cas a_read by (cases a) (simp_all add: fun_eq_iff split: if_splits)
      next
        case (Lock m)
        then show ?thesis using a_read by (cases a) (simp_all split: if_splits)
      next
        case (Unlock m)
        then show ?thesis using a_read by (cases a) (simp_all split: if_splits)
      next
        case (JumpIfZero r t)
        then show ?thesis using a_read by (cases a) (simp_all split: if_splits)
      next
        case Fence
        then show ?thesis using a_read by (cases a) (simp_all split: if_splits)
      qed
      ultimately show ?thesis using \<open>mem_of ?R = mem_of (exec_op q b s)\<close> by simp
    qed
  next
    case a_write: True
    show ?thesis
    proof (cases "is_write b")
      case False
      have "mem_of (exec_op q b s) = mem_of s" using False by (cases b) (simp_all split: if_splits)
      have "mem_of ?L = mem_of (exec_op p a s)"
        using False by (cases b) (simp_all split: if_splits)
      have "mem_of ?R = mem_of (exec_op p a (exec_op q b s))" by simp
      moreover have "mem_of (exec_op p a (exec_op q b s)) = mem_of (exec_op p a s)"
      proof (cases a)
        case (Read x r)
        then show ?thesis using a_write by simp
      next
        case (WriteConst x v)
        then show ?thesis using \<open>mem_of (exec_op q b s) = mem_of s\<close> by simp
      next
        case (WriteRegAdd x r d)
        then show ?thesis
          using pq \<open>mem_of (exec_op q b s) = mem_of s\<close>
          by (simp add: exec_frame_reg)
      next
        case (Cas x e n r)
        have "mem_of (exec_op q b s) x = mem_of s x"
          using \<open>mem_of (exec_op q b s) = mem_of s\<close> by simp
        have "mem_of (exec_op q b s) = mem_of s"
          using False by (cases b) (simp_all split: if_splits)
        then show ?thesis using Cas by (simp add: fun_eq_iff split: if_splits)
      next
        case (Lock m)
        then show ?thesis using \<open>mem_of (exec_op q b s) = mem_of s\<close> by simp
      next
        case (Unlock m)
        then show ?thesis using \<open>mem_of (exec_op q b s) = mem_of s\<close> by simp
      next
        case (JumpIfZero r t)
        then show ?thesis using a_write by simp
      next
        case Fence
        then show ?thesis using a_write by simp
      qed
      ultimately show ?thesis using \<open>mem_of ?L = mem_of (exec_op p a s)\<close> by simp
    next
      case b_write: True
    have res_diff: "resource_of a \<noteq> resource_of b"
    proof
      assume "resource_of a = resource_of b"
      moreover have "resource_of a \<noteq> RLocal" using a_write b_write by (cases a) auto
      moreover have "resource_of b \<noteq> RLocal" using a_write b_write by (cases b) auto
      ultimately have "conflict a b" using a_write b_write by (simp add: conflict_def)
      with ind show False by (simp add: independent_ops_def)
    qed
    show ?thesis
      using a_write b_write res_diff pq
      by (cases a; cases b)
        (auto simp: fun_upd_twist exec_frame_reg split: if_splits)
  qed
qed
next
  let ?L = "exec_op q b (exec_op p a s)"
  let ?R = "exec_op p a (exec_op q b s)"
  show "reg_of ?L = reg_of ?R"
  proof (rule ext)+
    fix t r
    show "reg_of ?L t r = reg_of ?R t r"
    proof (cases "t = p")
      case True
      then have tq: "t \<noteq> q" using pq by simp
      have "reg_of ?L p r = reg_of (exec_op p a s) p r"
        using pq by (simp add: exec_frame_reg)
      also have "\<dots> = reg_of (exec_op p a (exec_op q b s)) p r"
      proof (cases a)
        case (Read x r')
        have "independent_ops b (Read x r')"
          using ind Read by (simp add: independent_ops_sym)
        then have "mem_of (exec_op q b s) x = mem_of s x"
          by (rule exec_read_mem_stable)
        then show ?thesis using Read pq by (simp add: exec_reg_self exec_frame_reg)
      next
        case (Cas x e n r')
        have "mem_of (exec_op q b s) x = mem_of s x"
        proof (cases "resource_of b = RMem x")
          case True
          have "\<not> is_write b"
          proof
            assume "is_write b"
            then have "conflict a b" using Cas True by (simp add: conflict_def)
            with ind show False by (simp add: independent_ops_def)
          qed
          then show ?thesis using True by (cases b) (auto split: if_splits)
        next
          case False
          then show ?thesis by (rule exec_frame_mem)
        qed
        then show ?thesis using Cas pq by (simp add: exec_reg_self exec_frame_reg)
      qed (simp_all add: exec_reg_self exec_frame_reg pq)
      finally have "reg_of ?L p r = reg_of ?R p r" .
      with True show ?thesis by simp
    next
      case False
      then show ?thesis
      proof (cases "t = q")
        case True
        have "reg_of ?R q r = reg_of (exec_op q b s) q r"
          using pq by (simp add: exec_frame_reg)
        also have "\<dots> = reg_of ?L q r"
        proof (cases b)
          case (Read x r')
          have "independent_ops a (Read x r')"
            using ind Read by simp
          then have "mem_of (exec_op p a s) x = mem_of s x"
            by (rule exec_read_mem_stable)
          then show ?thesis using Read pq by (simp add: exec_reg_self exec_frame_reg)
        next
          case (Cas x e n r')
          have "mem_of (exec_op p a s) x = mem_of s x"
          proof (cases "resource_of a = RMem x")
            case True
            have "\<not> is_write a"
            proof
              assume "is_write a"
              then have "conflict a b" using Cas True by (simp add: conflict_def)
              with ind show False by (simp add: independent_ops_def)
            qed
            then show ?thesis using True by (cases a) (auto split: if_splits)
          next
            case False
            then show ?thesis by (rule exec_frame_mem)
          qed
          then show ?thesis using Cas pq by (simp add: exec_reg_self exec_frame_reg)
        qed (simp_all add: exec_reg_self exec_frame_reg pq pq[symmetric])
        finally have "reg_of ?R q r = reg_of ?L q r" .
        with True \<open>t \<noteq> p\<close> show ?thesis by simp
      next
        case False
        with \<open>t \<noteq> p\<close> show ?thesis
          by (simp add: exec_frame_reg)
      qed
    qed
  qed
next
  let ?L = "exec_op q b (exec_op p a s)"
  let ?R = "exec_op p a (exec_op q b s)"
  show "owner_of ?L = owner_of ?R"
  proof (cases "resource_of a")
    case RLocal
    have "owner_of ?L = owner_of (exec_op q b s)"
      using RLocal by (rule exec_local_preserves_owner_step)
    moreover have "owner_of ?R = owner_of (exec_op q b s)"
      using RLocal by (simp add: exec_local_owner)
    ultimately show ?thesis by simp
  next
    case a_mem: (RMem x)
    have "owner_of ?L = owner_of (exec_op q b s)"
      using a_mem by (rule exec_mem_preserves_owner_step)
    moreover have "owner_of ?R = owner_of (exec_op q b s)"
      using a_mem by (simp add: exec_owner_of_mem)
    ultimately show ?thesis by simp
  next
    case a_mutex: (RMutex m)
    show ?thesis
    proof (cases "resource_of b")
      case RLocal
      have "owner_of (exec_op q b s) = owner_of s"
        using RLocal by (rule exec_local_owner)
      then have "owner_of ?R = owner_of (exec_op p a s)"
        by (rule owner_of_exec_cong)
      moreover have "owner_of ?L = owner_of (exec_op p a s)"
        using RLocal by (simp add: exec_local_owner)
      ultimately show ?thesis by simp
    next
      case (RMem x)
      have "owner_of (exec_op q b s) = owner_of s"
        using RMem by (rule exec_owner_of_mem)
      then have "owner_of ?R = owner_of (exec_op p a s)"
        by (rule owner_of_exec_cong)
      moreover have "owner_of ?L = owner_of (exec_op p a s)"
        using RMem by (simp add: exec_owner_of_mem)
      ultimately show ?thesis by simp
    next
      case b_mutex: (RMutex m')
      show ?thesis
      proof (cases "m = m'")
        case True
        have "\<not> is_write a \<and> \<not> is_write b"
        proof -
          have "resource_of a = resource_of b" using a_mutex b_mutex True by simp
          moreover have "resource_of a \<noteq> RLocal" using a_mutex by simp
          ultimately show ?thesis
            using ind by (auto simp: independent_ops_def conflict_def)
        qed
        then show ?thesis using a_mutex b_mutex by (cases a; cases b) auto
      next
        case False
        then show ?thesis
          using a_mutex b_mutex by (cases a; cases b) (auto simp: fun_upd_twist)
      qed
    qed
  qed
qed

text \<open>
  Ромб независимости: если два разных процесса разрешены и их операции
  независимы, каждый остаётся разрешённым после шага другого, и оба порядка
  приводят в одно состояние. На этом стоит перестановка соседних шагов.
\<close>
theorem diamond:
  assumes "p \<noteq> q"
    and "next_op P p s = Some a"
    and "next_op P q s = Some b"
    and "enabled P p s"
    and "enabled P q s"
    and "independent_ops a b"
  shows "enabled P q (exec_op p a s) \<and>
         enabled P p (exec_op q b s) \<and>
         exec_op q b (exec_op p a s) = exec_op p a (exec_op q b s)"
proof -
  have en_q: "enabled P q (exec_op p a s)"
    using assms by (intro enabled_frame) auto
  have en_p: "enabled P p (exec_op q b s)"
    using assms independent_ops_sym by (intro enabled_frame) auto
  have comm: "exec_op q b (exec_op p a s) = exec_op p a (exec_op q b s)"
    using assms by (intro commute_independent_ops) auto
  show ?thesis using en_q en_p comm by simp
qed

end
