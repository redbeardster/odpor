theory Codegen_Z
  imports Main
begin

text \<open>
  Code target \<open>Z\<close> for Isabelle 2025.

  The serializer walks Code_Thingol and prints a Z specification:
  \<open>nat\<close> becomes \<open>\<nat>\<close>, \<open>int\<close> becomes \<open>\<int>\<close>, datatypes become free types,
  records become schemas, and executable equations become axiomatic
  descriptions. Equality dictionaries are omitted: Z equality is built in.
\<close>

text \<open>
  Эта теория регистрирует цель генерации кода \<open>Z\<close>. Сериализатор обходит
  промежуточное представление Code_Thingol и печатает спецификацию: типы
  данных становятся свободными типами Z, записи — схемами, исполняемые
  уравнения — аксиоматическими описаниями. Встроенные типы и операции HOL
  не печатаются отдельно, потому что у Z уже есть числа, списки, равенство
  и логические связки. Теория \<open>Opdr_Export_Z\<close> вызывает эту цель.
\<close>

ML \<open>
structure Z_Serializer =
struct

open Basic_Code_Thingol;
open Code_Thingol;
open Code_Symbol;

(* Берёт короткое имя без квалификатора модуля. Нужно, чтобы в Z печатать
   локальные имена вроде nat, а не полные пути Isabelle. *)
fun base_name s = Long_Name.base_name s;

(* Достаёт строковое имя символа Code_Thingol: константы, конструктора типа,
   класса, отношения классов, экземпляра класса или модуля. Дальше сериализатор
   работает уже со строками, а не с вариантами символа. *)
fun sym_name (Constant c) = c
  | sym_name (Type_Constructor tyco) = tyco
  | sym_name (Type_Class class) = class
  | sym_name (Class_Relation (a, b)) = a ^ "_" ^ b
  | sym_name (Class_Instance (tyco, class)) = tyco ^ "_" ^ class
  | sym_name (Module m) = m;

(* Превращает имя Isabelle в идентификатор Z: отбрасывает квалификатор,
   заменяет точку и штрих на подчёркивание. Пустое имя заменяется на x,
   чтобы печать не дала безымянной переменной. *)
fun z_ident s =
  let
    val raw = base_name s;
    val cleaned = String.implode (map (fn #"." => #"_" | #"'" => #"_" | c => c) (String.explode raw));
  in
    if cleaned = "" then "x" else cleaned
  end;

(* Имя константы в Z совпадает с очищенным идентификатором. Отдельная функция
   оставляет место для особой печати констант, если она понадобится. *)
fun z_const_name c = z_ident c;

(* Узнаёт конструктор типа натуральных чисел Nat.nat. Такие типы печатаются
   как встроенное множество ℕ, а не как свободный тип. *)
fun is_nat_tyco "Nat.nat" = true
  | is_nat_tyco _ = false;

(* Узнаёт конструктор типа целых чисел Int.int. В Z он печатается как ℤ. *)
fun is_int_tyco "Int.int" = true
  | is_int_tyco _ = false;

(* Узнаёт внутренний тип двоичных цифр Num.num. Его не печатают: литералы
   чисел восстанавливаются отдельно и выводятся уже как десятичные константы. *)
fun is_num_tyco "Num.num" = true
  | is_num_tyco _ = false;

(* Решает, что тип не нужно объявлять в Z: функции, булевы значения, единица,
   пары, списки, option, а также nat, int и num уже есть в целевом языке
   или кодируются особым образом. *)
fun skip_tyco "fun" = true
  | skip_tyco "HOL.bool" = true
  | skip_tyco "Product_Type.unit" = true
  | skip_tyco "Product_Type.prod" = true
  | skip_tyco "List.list" = true
  | skip_tyco "Option.option" = true
  | skip_tyco tyco = is_nat_tyco tyco orelse is_int_tyco tyco orelse is_num_tyco tyco;

(* Решает, что константу не нужно печатать как отдельную операцию Z.
   Пропускаются словари равенства, комбинаторы case, арифметика, сравнения,
   логические связки, обновление функции, операции списков и внутренности
   числительных: сериализатор печатает их встроенным синтаксисом Z. *)
fun skip_const c =
  let
    val b = base_name c;
  in
    String.isPrefix "equal_" b orelse
    String.isPrefix "case_" b orelse
    member (op =) [
      "plus_num", "BitM", "sub", "dup", "Pos", "Neg", "One", "Bit0", "Bit1",
      "zero_nat", "zero_int", "one_int", "Suc",
      "plus_int", "minus_int", "uminus_int", "less_nat", "less_eq_nat",
      "equal_nat", "equal_int",
      "eq", "equal", "conj", "disj", "Not", "If",
      "fun_upd", "append", "gen_length", "size_list", "is_none",
      "nat_of_num", "int_of_num"
    ] b orelse
    String.isPrefix "Num." c orelse
    (String.isPrefix "Int." c andalso not (String.isPrefix "Int.int" c))
  end;

(* Главная функция печати: по имени модуля и программе Code_Thingol собирает
   текст спецификации Z. Сначала обходит граф объявлений, затем печатает
   свободные типы, схемы записей и аксиоматические описания операций. *)
fun z_program module_name program =
  let
    val nodes = Graph.fold (fn (sym, (stmt, _)) => cons (sym, stmt)) program [];

    (* Возвращает объявление символа в графе программы. Нужно, чтобы по имени
       конструктора или типа достать его уравнение или список конструкторов. *)
    fun stmt_of sym = Graph.get_node program sym;

    (* Для конструктора данных находит тип-владелец и типы аргументов.
       Это нужно при печати применений конструктора и при разборе записей. *)
    fun constr_info sym =
      case stmt_of sym of
        Datatypecons tyco =>
          let
            val Datatype (_, cos) = stmt_of (Type_Constructor tyco);
            val tys = snd (the (find_first (fn ((c, _), _) => c = sym_name sym) cos));
          in (tyco, tys) end
      | _ => error ("Z_Serializer: not a constructor: " ^ marker sym);

    (* Печатает тип HOL в синтаксис Z: функция становится стрелкой, пара —
       декартовым произведением, список — последовательностью seq, option —
       свободным типом OPTION. Запись программы печатается как схема PROGRAM. *)
    fun print_ty (tyco `%% tys) =
          if tyco = "fun" then
            (case tys of
              [ty1, ty2] => print_ty_atom ty1 ^ " → " ^ print_ty ty2
            | _ => error "Z_Serializer: malformed function type")
          else if tyco = "Product_Type.prod" then
            (case tys of
              [ty1, ty2] => print_ty_atom ty1 ^ " × " ^ print_ty_atom ty2
            | _ => error "Z_Serializer: malformed product type")
          else if tyco = "List.list" then
            (case tys of
              [ty] => "seq " ^ print_ty_atom ty
            | _ => error "Z_Serializer: malformed list type")
          else if tyco = "Option.option" then
            (case tys of
              [ty] => "OPTION[" ^ print_ty ty ^ "]"
            | _ => error "Z_Serializer: malformed option type")
          else if tyco = "Opdr_Language.program.program_ext" then "PROGRAM"
          else if null tys then print_tyco tyco
          else print_tyco tyco ^ "[" ^ commas (map print_ty tys) ^ "]"
      | print_ty (ITyVar v) = z_ident v

    (* Печатает тип в позиции аргумента: стрелку и произведение заключает
       в скобки, чтобы приоритет операций Z не изменил смысл. *)
    and print_ty_atom ty =
          case ty of
            "fun" `%% _ => "(" ^ print_ty ty ^ ")"
          | "Product_Type.prod" `%% _ => "(" ^ print_ty ty ^ ")"
          | _ => print_ty ty

    (* Печатает имя конструктора типа. Встроенные числа и булев тип получают
       обозначения Z; состояния, программа, операции и акторы TSO получают
       короткие имена схем и свободных типов, которые читает docs/z/opdr.zed. *)
    and print_tyco tyco =
      if is_nat_tyco tyco then "ℕ"
      else if is_int_tyco tyco then "ℤ"
      else if tyco = "HOL.bool" then "𝔹"
      else if tyco = "Product_Type.unit" then "UNIT"
      else if tyco = "Opdr_Semantics.state" then "STATE"
      else if tyco = "Opdr_Tso.tso_state" then "TSOSTATE"
      else if tyco = "Opdr_Language.program.program_ext" then "PROGRAM"
      else if tyco = "Opdr_Language.op" then "OP"
      else if tyco = "Opdr_Language.resource" then "RESOURCE"
      else if tyco = "Opdr_Tso.tactor" then "TACTOR"
      else z_ident tyco;

    (* Считает тип записью, если у него ровно один конструктор и имя этого
       конструктора начинается с make_ или заканчивается на _ext. Такие типы
       печатаются схемами Z, а не свободными типами. *)
    fun is_record_tyco tyco =
      case try stmt_of (Type_Constructor tyco) of
        SOME (Datatype (_, [((co, _), _)])) =>
          let val b = base_name co
          in String.isPrefix "make_" b orelse String.isSuffix "_ext" b end
      | _ => false;

    (* Восстанавливает поля записи по селекторам: ищет функции, которые
       разбирают конструктор записи и возвращают одну из его переменных.
       Если селектор не найден, поле получает запасное имя fieldN. *)
    fun selector_fields tyco =
      let
        val Datatype (_, [((co, _), argtys)]) = stmt_of (Type_Constructor tyco);
        val n = length argtys;
        (* Ищет позицию переменной v среди аргументов образца конструктора.
           Номер нужен, чтобы связать селектор с типом соответствующего поля. *)
        fun index_of_var v args =
          let
            (* Линейный проход по аргументам образца: возвращает номер
               переменной v либо ~1, если такой переменной нет. *)
            fun walk _ [] = ~1
              | walk i (IVar (SOME v') :: rest) = if v' = v then i else walk (i + 1) rest
              | walk i (_ :: rest) = walk (i + 1) rest;
          in walk 0 args end;
        (* Если узел графа — селектор данной записи, возвращает номер поля,
           имя селектора и тип поля. Иначе возвращает NONE. *)
        fun field_of_selector (Constant c, Fun (((_, ty), eqs), _)) =
              let
                val (argtys_sel, _) = unfold_fun ty;
              in
                case (argtys_sel, eqs) of
                  (rec_tyco `%% _ :: _, ((([pat], body), _) :: _)) =>
                    if rec_tyco = tyco then
                      (case (unfold_const_app pat, body) of
                        (SOME ({sym = Constant co', ...}, args), IVar (SOME v)) =>
                          if co' = co then
                            (case index_of_var v args of
                              ~1 => NONE
                            | i => SOME (i, z_ident c, nth argtys i))
                          else NONE
                      | _ => NONE)
                    else NONE
                | _ => NONE
              end
          | field_of_selector _ = NONE;
        val found = map_filter field_of_selector nodes;
        (* Для номера i берёт найденный селектор либо запасное имя field. *)
        fun field_at i =
          case find_first (fn (j, _, _) => j = i) found of
            SOME (_, name, ty) => (name, ty)
          | NONE => ("field" ^ string_of_int (i + 1), nth argtys i);
      in map field_at (0 upto (n - 1)) end;

    (* Печатает свободный тип Z: имя и список конструкторов, разделённых |.
       Конструктор с аргументами получает их типы в угловых скобках. *)
    fun print_free_type (tyco, _, cos) =
      let
        (* Печатает один конструктор свободного типа. *)
        fun print_co ((co, _), []) = z_const_name co
          | print_co ((co, _), tys) =
              z_const_name co ^ "⟨" ^ commas (map print_ty tys) ^ "⟩";
      in
        print_tyco tyco ^ " ::= " ^ space_implode " | " (map print_co cos)
      end;

    (* Печатает схему Z для записи: имя схемы и строки поле : тип.
       Поля more и field6, а также полиморфные хвосты расширяемых записей
       отбрасываются, чтобы схема содержала только предметные поля. *)
    fun print_schema tyco =
      let
        val fields =
          selector_fields tyco
          |> filter (fn (name, ty) => name <> "more" andalso name <> "field6" andalso
               (case ty of ITyVar _ => false | _ => true));
      in
        print_tyco tyco ^ "\n" ^
        cat_lines (map (fn (name, ty) => "  " ^ name ^ " : " ^ print_ty ty) fields)
      end;

    (* Распознаёт внутреннее двоичное числительное Num.num и возвращает его
       целое значение. Нужно, чтобы литералы в уравнениях печатать десятичными
       цифрами, а не цепочкой Bit0/Bit1. *)
    fun numeral_of_num t =
      case unfold_const_app t of
        SOME ({sym = Constant c, ...}, []) =>
          if base_name c = "One" then SOME 1 else NONE
      | SOME ({sym = Constant c, ...}, [n]) =>
          (case numeral_of_num n of
            NONE => NONE
          | SOME k =>
              if base_name c = "Bit0" then SOME (2 * k)
              else if base_name c = "Bit1" then SOME (2 * k + 1)
              else NONE)
      | _ => NONE;

    (* Распознаёт целочисленный литерал: ноль, положительное или отрицательное
       числительное. Если терм не литерал, возвращает NONE. *)
    fun numeral_of_int t =
      case unfold_const_app t of
        SOME ({sym = Constant c, ...}, []) =>
          if member (op =) ["zero_int", "Zero_int"] (base_name c) then SOME 0 else NONE
      | SOME ({sym = Constant c, ...}, [n]) =>
          (case numeral_of_num n of
            NONE => NONE
          | SOME k =>
              if base_name c = "Pos" then SOME k
              else if base_name c = "Neg" then SOME (~ k)
              else NONE)
      | _ => NONE;

    (* Распознаёт натуральный литерал как ноль, башню Suc или nat_of_num.
       Нужно для той же десятичной печати, что и у целых литералов:
       иначе в Z остаётся вызов nat_of_num, а сама константа не печатается. *)
    fun numeral_of_nat t =
      case unfold_const_app t of
        SOME ({sym = Constant c, ...}, []) =>
          if member (op =) ["zero_nat", "Zero_nat"] (base_name c) then SOME 0 else NONE
      | SOME ({sym = Constant c, ...}, [n]) =>
          if base_name c = "Suc" then
            (case numeral_of_nat n of SOME k => SOME (k + 1) | NONE => NONE)
          else if base_name c = "nat_of_num" then numeral_of_num n
          else NONE
      | _ => NONE;

    (* Печатает терм: сначала пытается свернуть его в числовой литерал,
       иначе передаёт печать общей функции print_term_raw. *)
    fun print_term t =
      case numeral_of_int t of
        SOME k => signed_string_of_int k
      | NONE =>
          (case numeral_of_nat t of
            SOME k => string_of_int k
          | NONE => print_term_raw t)

    (* Печатает терм без предварительной свёртки литералов: переменные,
       константы, применения, лямбды, разбор случаев и let. Лямбда становится
       конструкцией λ ... • ..., а let печатается отдельной функцией. *)
    and print_term_raw (IVar NONE) = "_"
      | print_term_raw (IVar (SOME v)) = z_ident v
      | print_term_raw (IConst const) = print_app (const, [])
      | print_term_raw (t as _ `$ _) =
          (case unfold_const_app t of
            SOME app => print_app app
          | NONE =>
              let val (head, args) = unfold_app t
              in "(" ^ print_term head ^ " " ^ space_implode " " (map print_term_atom args) ^ ")"
              end)
      | print_term_raw (t as _ `|=> _) =
          let
            val (binds, body) = unfold_abs t;
            (* Печатает связывание лямбды: имя или подчёркивание и тип. *)
            fun print_bind (NONE, ty) = "_ : " ^ print_ty ty
              | print_bind (SOME v, ty) = z_ident v ^ " : " ^ print_ty ty;
          in
            "(λ " ^ commas (map print_bind binds) ^ " • " ^ print_term body ^ ")"
          end
      | print_term_raw (case_expr as ICase {term = t, clauses, ...}) =
          (case split_let case_expr of
            SOME _ =>
              let val (binds, body) = unfold_let case_expr
              in print_lets binds body end
          | NONE =>
              "(case " ^ print_term t ^ " of\n" ^
              cat_lines (map_index (fn (i, (p, b)) =>
                "   " ^ (if i = 0 then "  " else "| ") ^ print_pat p ^ " ⇒ " ^ print_term b) clauses) ^
              ")")

    (* Переименовывает свободные переменные терма по таблице mapping.
       Нужно при печати let: имена образца получают префикс f_, чтобы не
       столкнуться с полями схемы и другими связываниями. *)
    and rename_var mapping (IVar NONE) = IVar NONE
      | rename_var mapping (IVar (SOME v)) =
          IVar (SOME (case AList.lookup (op =) mapping v of SOME v' => v' | NONE => v))
      | rename_var mapping (IConst c) = IConst c
      | rename_var mapping (t1 `$ t2) = rename_var mapping t1 `$ rename_var mapping t2
      | rename_var mapping ((v, ty) `|=> (body, ty')) =
          (v, ty) `|=> (rename_var mapping body, ty')
      | rename_var mapping (ICase {term, typ, clauses, primitive}) =
          ICase {
            term = rename_var mapping term,
            typ = typ,
            clauses = map (fn (p, b) => (rename_var mapping p, rename_var mapping b)) clauses,
            primitive = rename_var mapping primitive
          }

    (* Собирает имена переменных образца. Список нужен, чтобы построить
       переименование перед печатью let. *)
    and pat_vars (IVar NONE) = []
      | pat_vars (IVar (SOME v)) = [v]
      | pat_vars t =
          (case unfold_const_app t of
            SOME (_, args) => maps pat_vars args
          | NONE => [])

    (* Печатает цепочку let: каждое связывание становится (let pat == rhs • ...).
       Переменные образца переименовываются, чтобы тело видело свежие имена. *)
    and print_lets [] body = print_term body
      | print_lets (((pat, _), rhs) :: rest) body =
          let
            val mapping = map (fn v => (v, "f_" ^ z_ident v)) (pat_vars pat);
            val pat' = rename_var mapping pat;
            val body' = rename_var mapping body;
            val rest' = map (fn ((p, ty), r) => ((rename_var mapping p, ty), rename_var mapping r)) rest;
          in
            "(let " ^ print_pat pat' ^ " == " ^ print_term rhs ^ " • " ^ print_lets rest' body' ^ ")"
          end

    (* Печатает терм как атом применения: составное выражение берёт в скобки. *)
    and print_term_atom t =
          case t of
            IVar _ => print_term t
          | IConst _ => print_term t
          | _ => "(" ^ print_term t ^ ")"

    (* Печатает образец уравнения или ветви case. Ноль, пустой список, Cons,
       пара, none, some и булевы константы получают синтаксис Z; прочие
       конструкторы печатаются своим именем и аргументами. *)
    and print_pat (IVar NONE) = "_"
      | print_pat (IVar (SOME v)) = z_ident v
      | print_pat t =
          (case unfold_const_app t of
            SOME ({sym, ...}, args) =>
              let val c = case sym of Constant name => name | _ => error "Z_Serializer: pattern symbol"
              in
                if member (op =) ["zero_nat", "Zero_nat", "zero_int", "Zero_int"] (base_name c) then "0"
                else if base_name c = "Nil" then "⟨⟩"
                else if base_name c = "Cons" then
                  (case args of
                    [x, xs] => "⟨" ^ print_pat x ^ "⟩ ⌢ " ^ print_pat xs
                  | _ => error "Z_Serializer: malformed Cons pattern")
                else if base_name c = "Pair" then
                  "(" ^ commas (map print_pat args) ^ ")"
                else if base_name c = "None" then "none"
                else if base_name c = "Some" then
                  (case args of [x] => "some⟨" ^ print_pat x ^ "⟩" | _ => error "Z_Serializer: malformed Some")
                else if base_name c = "True" then "true"
                else if base_name c = "False" then "false"
                else if null args then z_const_name c
                else z_const_name c ^ "⟨" ^ commas (map print_pat args) ^ "⟩"
              end
          | NONE => error "Z_Serializer: unsupported pattern")

    (* Печатает применение константы. Встроенные операции HOL переводятся
       во встроенный синтаксис Z: арифметика, сравнения, равенство, длина
       списка, связки, if, обновление функции, конкатенация и конструкторы
       списков, option и пар. Остальные константы печатаются вызовом функции. *)
    and print_app ({sym, ...}, ts) =
      let
        val c = case sym of Constant name => name | _ => z_ident (sym_name sym);
        val b = base_name c;
        (* Печатает i-й аргумент применения. *)
        fun arg i = print_term (nth ts i);
        (* Печатает i-й аргумент как атом, чтобы сохранить скобки. *)
        fun atom i = print_term_atom (nth ts i);
      in
        if b = "True" then "true"
        else if b = "False" then "false"
        else if b = "Unity" then "()"
        else if member (op =) ["zero_nat", "Zero_nat", "zero_int", "Zero_int"] b andalso null ts then "0"
        else if b = "one_int" andalso null ts then "1"
        else if b = "Suc" andalso length ts = 1 then "(" ^ arg 0 ^ " + 1)"
        else if b = "plus_int" andalso length ts = 2 then "(" ^ arg 0 ^ " + " ^ arg 1 ^ ")"
        else if b = "minus_int" andalso length ts = 2 then "(" ^ arg 0 ^ " − " ^ arg 1 ^ ")"
        else if b = "uminus_int" andalso length ts = 1 then "(− " ^ arg 0 ^ ")"
        else if b = "less_nat" andalso length ts = 2 then "(" ^ arg 0 ^ " < " ^ arg 1 ^ ")"
        else if b = "less_eq_nat" andalso length ts = 2 then "(" ^ arg 0 ^ " ≤ " ^ arg 1 ^ ")"
        else if (String.isPrefix "equal_" b orelse member (op =) ["eq", "equal"] b) andalso length ts = 2 then
          "(" ^ arg 0 ^ " = " ^ arg 1 ^ ")"
        else if (String.isPrefix "equal_" b orelse b = "equal") andalso length ts = 3 then
          "(" ^ arg 1 ^ " = " ^ arg 2 ^ ")"
        else if (b = "size_list" orelse b = "gen_length") andalso length ts = 1 then
          "(#" ^ arg 0 ^ ")"
        else if b = "nth" andalso length ts = 2 then
          "nth(" ^ arg 0 ^ ", " ^ arg 1 ^ ")"
        else if b = "conj" andalso length ts = 2 then "(" ^ arg 0 ^ " ∧ " ^ arg 1 ^ ")"
        else if b = "disj" andalso length ts = 2 then "(" ^ arg 0 ^ " ∨ " ^ arg 1 ^ ")"
        else if b = "Not" andalso length ts = 1 then "(¬ " ^ arg 0 ^ ")"
        else if b = "If" andalso length ts = 3 then
          "(if " ^ arg 0 ^ " then " ^ arg 1 ^ " else " ^ arg 2 ^ ")"
        else if b = "fun_upd" andalso length ts = 4 then
          "(" ^ arg 1 ^ " ⊕ {" ^ arg 2 ^ " ↦ " ^ arg 3 ^ "})"
        else if b = "fun_upd" andalso length ts = 3 then
          "(" ^ arg 0 ^ " ⊕ {" ^ arg 1 ^ " ↦ " ^ arg 2 ^ "})"
        else if b = "append" andalso length ts = 2 then "(" ^ arg 0 ^ " ⌢ " ^ arg 1 ^ ")"
        else if b = "Nil" andalso null ts then "⟨⟩"
        else if b = "Cons" andalso length ts = 2 then "(⟨" ^ arg 0 ^ "⟩ ⌢ " ^ arg 1 ^ ")"
        else if b = "None" andalso null ts then "none"
        else if b = "Some" andalso length ts = 1 then "some⟨" ^ arg 0 ^ "⟩"
        else if b = "Pair" andalso length ts = 2 then "(" ^ arg 0 ^ ", " ^ arg 1 ^ ")"
        else if b = "is_none" andalso length ts = 1 then "(" ^ arg 0 ^ " = none)"
        else if is_constr program sym then
          if null ts then z_const_name c
          else z_const_name c ^ "⟨" ^ commas (map print_term ts) ^ "⟩"
        else if null ts then z_const_name c
        else z_const_name c ^ "(" ^ commas (map print_term ts) ^ ")"
      end;

    (* Печатает исполняемую константу как аксиоматическое описание Z:
       сигнатура и уравнения с кванторами по переменным образцов.
       Константы из skip_const дают пустую строку и в спецификацию не входят. *)
    fun print_fun (Constant c, Fun (((vs, ty), eqs), _)) =
          if skip_const c then ""
          else
            let
              val (argtys, resty) = unfold_fun ty;
              val sig_ty =
                if null argtys then print_ty resty
                else fold_rev (fn ty' => fn acc => print_ty_atom ty' ^ " → " ^ acc) argtys (print_ty resty);
              (* Печатает одно уравнение: квантор по переменным образцов,
                 левую часть с образцами и правую часть — тело уравнения. *)
              fun print_eq (pats, body) =
                let
                  val vars =
                    fold (fn pat => fn acc =>
                      fold_varnames (fn v => fn acc' =>
                        if member (op =) acc' v then acc' else acc' @ [v]) pat acc) pats [];
                  val quant =
                    if null vars then ""
                    else "∀ " ^ commas (map z_ident vars) ^ " • ";
                  val lhs =
                    if null pats then z_const_name c
                    else z_const_name c ^ "(" ^ commas (map print_pat pats) ^ ")";
                in
                  "  " ^ quant ^ lhs ^ " = " ^ print_term body
                end;
              val eq_texts = map (print_eq o fst) eqs;
            in
              "┌ " ^ z_const_name c ^ " : " ^ sig_ty ^ "\n" ^
              cat_lines eq_texts ^ "\n" ^
              "└"
            end
      | print_fun _ = "";

    (* Собирает пользовательские типы данных программы, пропуская встроенные
       типы и пустые объявления. Дальше список делится на свободные типы и схемы. *)
    val datatypes =
      map_filter (fn (Type_Constructor tyco, Datatype (vs, cos)) =>
            if skip_tyco tyco orelse null cos then NONE else SOME (tyco, vs, cos)
          | _ => NONE) nodes;

    (* Печатает свободные типы: все собранные типы данных, которые не являются
       записями. Записи уходят в схемы. *)
    val free_types =
      map_filter (fn (tyco, vs, cos) =>
        if is_record_tyco tyco then NONE else SOME (print_free_type (tyco, vs, cos))) datatypes;

    (* Печатает схемы Z для типов, распознанных как записи. *)
    val schemas =
      map_filter (fn (tyco, _, _) =>
        if is_record_tyco tyco then SOME (print_schema tyco) else NONE) datatypes;

    (* Печатает аксиоматические описания всех функций программы, кроме
       пропущенных встроенных констант. *)
    val funs =
      map_filter (fn (sym, stmt) =>
        case stmt of
          Fun _ =>
            let val text = print_fun (sym, stmt)
            in if text = "" then NONE else SOME text end
        | _ => NONE) nodes;

    (* Заголовок файла Z: пометка генератора, соглашение о печати чисел и
       объявление свободного типа OPTION, которого нет среди типов программы. *)
    val header =
      cat_lines [
        "(* Generated by Isabelle/HOL Codegen_Z. Module: " ^ module_name ^ ". *)",
        "(* nat is printed as ℕ, int as ℤ. *)",
        "",
        "OPTION[T] ::= none | some⟨T⟩",
        ""
      ];
  in
    header ^
    "(* Free types *)\n\n" ^ cat_lines free_types ^ "\n\n" ^
    "(* Schemas *)\n\n" ^ cat_lines schemas ^ "\n\n" ^
    "(* Operations *)\n\n" ^ space_implode "\n\n" funs ^ "\n"
  end;

(* Точка входа цели кода: принимает программу Code_Thingol и возвращает
   один файл zed с текстом, который собрала z_program. Остальные аргументы
   сериализатора Isabelle здесь не используются. *)
fun serialize (_ : Proof.context)
    ({module_name, ...} : {
      reserved_syms: string list,
      identifiers: Code_Printer.identifiers,
      includes: (string * Pretty.T) list,
      class_syntax: string -> string option,
      tyco_syntax: string -> Code_Printer.tyco_syntax option,
      const_syntax: string -> Code_Printer.const_syntax option,
      module_name: string})
    (program : Code_Thingol.program) (_ : Code_Symbol.T list) =
  let
    val text = z_program module_name program;
  in
    (Code_Target.Singleton ("zed", Pretty.str text), fn _ => NONE)
  end;

(* Литералы цели Z: строки в кавычках, числа десятичной записью, пустой
   список как ⟨⟩. Поле infix_cons задаёт внутреннее имя конструктора Cons
   для печати списков генератором Isabelle. *)
val literals = Code_Printer.Literals {
  literal_string = fn s => "\"" ^ s ^ "\"",
  literal_numeral = signed_string_of_int,
  literal_list = fn _ => Pretty.str "⟨⟩",
  infix_cons = (5, "Cons")
};

end;
\<close>

text \<open>
  Команда \<open>setup\<close> регистрирует язык \<open>Z\<close> в генераторе кода Isabelle.
  Сериализатор — \<open>Z_Serializer.serialize\<close>, литералы берутся из той же
  структуры. Проверка цели требует непустой файл \<open>opdr.zed\<close>. Повторная
  регистрация той же цели не считается ошибкой.
\<close>
setup \<open>
  let
    val language = {
      serializer = Code_Target.parse_args (Scan.succeed Z_Serializer.serialize),
      literals = Z_Serializer.literals,
      check = {
        env_var = "HOME",
        make_destination = fn p => Path.append p (Path.basic "opdr.zed"),
        make_command = K "test -s opdr.zed"
      },
      evaluation_args = []
    };
  in
    fn thy =>
      Code_Target.add_language ("Z", language) thy
      handle ERROR msg =>
        if String.isSubstring "overwrite existing target" msg then thy
        else raise ERROR msg
  end
\<close>

end
