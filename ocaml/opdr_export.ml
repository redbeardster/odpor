module Opdr : sig
  type num
  type int
  type nat
  type tactor = AProc of nat | AFlush of nat
  type op = Read of nat * nat | WriteConst of nat * int |
    WriteRegAdd of nat * nat * int | Cas of nat * int * int * nat | Lock of nat
    | Unlock of nat | JumpIfZero of nat * nat | Fence
  type tso_state
  type state
  type resource
  type 'a program_ext
  val owner_of : state -> nat -> nat option
  val n_mutexes : 'a program_ext -> nat
  val n_vars : 'a program_ext -> nat
  val n_regs : 'a program_ext -> nat
  val n_procs : 'a program_ext -> nat
  val pc_of : state -> nat -> nat
  val code : 'a program_ext -> nat -> op list
  val next_op : unit program_ext -> nat -> state -> op option
  val reg_of : state -> nat -> nat -> int
  val mem_of : state -> nat -> int
  val exec_op : nat -> op -> state -> state
  val step : unit program_ext -> nat -> state -> state option
  val run : unit program_ext -> state -> nat list -> state option
  val tbuf_of : tso_state -> nat -> (nat * int) list
  val towner_of : tso_state -> nat -> nat option
  val tpc_of : tso_state -> nat -> nat
  val tso_next_op : unit program_ext -> nat -> tso_state -> op option
  val treg_of : tso_state -> nat -> nat -> int
  val tmem_of : tso_state -> nat -> int
  val tso_exec_op : nat -> op -> tso_state -> tso_state
  val tso_flush : nat -> tso_state -> tso_state
  val tso_step : unit program_ext -> tactor -> tso_state -> tso_state option
  val tso_run : unit program_ext -> tso_state -> tactor list -> tso_state option
  val nat_suc : nat -> nat
  val nat_zero : nat
  val tso_enabled : unit program_ext -> tactor -> tso_state -> bool
  val mk_program :
    nat -> nat -> nat -> nat -> (nat -> op list) -> unit program_ext
  val enabled : unit program_ext -> nat -> state -> bool
  val int_eq_exec : int -> int -> bool
  val nat_eq_exec : nat -> nat -> bool
  val int_neg_exec : int -> int
  val finished_exec : unit program_ext -> state -> bool
  val terminal_exec : unit program_ext -> state -> bool
  val conflict : op -> op -> bool
  val initial_tso_state : tso_state
  val int_of_nat_exec : nat -> int
  val prog_spinlock : unit program_ext
  val initial_state : state
  val tso_finished_exec : unit program_ext -> tso_state -> bool
  val tso_terminal_exec : unit program_ext -> tso_state -> bool
  val prog_spinlock_n : nat -> unit program_ext
  val prog_mutex_cycle : nat -> unit program_ext
  val independent_ops : op -> op -> bool
  val prog_mutex_deadlock : unit program_ext
end = struct

type num = One | Bit0 of num | Bit1 of num;;

type int = Zero_int | Pos of num | Neg of num;;

let one_inta : int = Pos One;;

type 'a one = {one : 'a};;
let one _A = _A.one;;

let one_int = ({one = one_inta} : int one);;

let rec plus_num
  x0 x1 = match x0, x1 with Bit1 m, Bit1 n -> Bit0 (plus_num (plus_num m n) One)
    | Bit1 m, Bit0 n -> Bit1 (plus_num m n)
    | Bit1 m, One -> Bit0 (plus_num m One)
    | Bit0 m, Bit1 n -> Bit1 (plus_num m n)
    | Bit0 m, Bit0 n -> Bit0 (plus_num m n)
    | Bit0 m, One -> Bit1 m
    | One, Bit1 n -> Bit0 (plus_num n One)
    | One, Bit0 n -> Bit1 n
    | One, One -> Bit0 One;;

let rec uminus_int = function Neg m -> Pos m
                     | Pos m -> Neg m
                     | Zero_int -> Zero_int;;

let rec bitM = function One -> One
               | Bit0 n -> Bit1 (bitM n)
               | Bit1 n -> Bit1 (Bit0 n);;

let rec dup = function Neg n -> Neg (Bit0 n)
              | Pos n -> Pos (Bit0 n)
              | Zero_int -> Zero_int;;

let rec plus_inta k l = match k, l with Neg m, Neg n -> Neg (plus_num m n)
                    | Neg m, Pos n -> sub n m
                    | Pos m, Neg n -> sub m n
                    | Pos m, Pos n -> Pos (plus_num m n)
                    | Zero_int, l -> l
                    | k, Zero_int -> k
and sub
  x0 x1 = match x0, x1 with Bit0 m, Bit1 n -> minus_int (dup (sub m n)) one_inta
    | Bit1 m, Bit0 n -> plus_inta (dup (sub m n)) one_inta
    | Bit1 m, Bit1 n -> dup (sub m n)
    | Bit0 m, Bit0 n -> dup (sub m n)
    | One, Bit1 n -> Neg (Bit0 n)
    | One, Bit0 n -> Neg (bitM n)
    | Bit1 m, One -> Pos (Bit0 m)
    | Bit0 m, One -> Pos (bitM m)
    | One, One -> Zero_int
and minus_int k l = match k, l with Neg m, Neg n -> sub n m
                | Neg m, Pos n -> Neg (plus_num m n)
                | Pos m, Neg n -> Pos (plus_num m n)
                | Pos m, Pos n -> sub m n
                | Zero_int, l -> uminus_int l
                | k, Zero_int -> k;;

type 'a plus = {plus : 'a -> 'a -> 'a};;
let plus _A = _A.plus;;

let plus_int = ({plus = plus_inta} : int plus);;

type 'a zero = {zero : 'a};;
let zero _A = _A.zero;;

let zero_int = ({zero = Zero_int} : int zero);;

type 'a semigroup_add = {plus_semigroup_add : 'a plus};;

type 'a numeral =
  {one_numeral : 'a one; semigroup_add_numeral : 'a semigroup_add};;

let semigroup_add_int = ({plus_semigroup_add = plus_int} : int semigroup_add);;

let numeral_int =
  ({one_numeral = one_int; semigroup_add_numeral = semigroup_add_int} :
    int numeral);;

let rec times_num
  m n = match m, n with
    Bit1 m, Bit1 n -> Bit1 (plus_num (plus_num m n) (Bit0 (times_num m n)))
    | Bit1 m, Bit0 n -> Bit0 (times_num (Bit1 m) n)
    | Bit0 m, Bit1 n -> Bit0 (times_num m (Bit1 n))
    | Bit0 m, Bit0 n -> Bit0 (Bit0 (times_num m n))
    | One, n -> n
    | m, One -> m;;

let rec times_inta k l = match k, l with Neg m, Neg n -> Pos (times_num m n)
                     | Neg m, Pos n -> Neg (times_num m n)
                     | Pos m, Neg n -> Neg (times_num m n)
                     | Pos m, Pos n -> Pos (times_num m n)
                     | Zero_int, l -> Zero_int
                     | k, Zero_int -> Zero_int;;

type 'a times = {times : 'a -> 'a -> 'a};;
let times _A = _A.times;;

type 'a power = {one_power : 'a one; times_power : 'a times};;

let times_int = ({times = times_inta} : int times);;

let power_int = ({one_power = one_int; times_power = times_int} : int power);;

type 'a ab_semigroup_add = {semigroup_add_ab_semigroup_add : 'a semigroup_add};;

type 'a semigroup_mult = {times_semigroup_mult : 'a times};;

type 'a semiring =
  {ab_semigroup_add_semiring : 'a ab_semigroup_add;
    semigroup_mult_semiring : 'a semigroup_mult};;

let ab_semigroup_add_int =
  ({semigroup_add_ab_semigroup_add = semigroup_add_int} :
    int ab_semigroup_add);;

let semigroup_mult_int =
  ({times_semigroup_mult = times_int} : int semigroup_mult);;

let semiring_int =
  ({ab_semigroup_add_semiring = ab_semigroup_add_int;
     semigroup_mult_semiring = semigroup_mult_int}
    : int semiring);;

type 'a mult_zero = {times_mult_zero : 'a times; zero_mult_zero : 'a zero};;

let mult_zero_int =
  ({times_mult_zero = times_int; zero_mult_zero = zero_int} : int mult_zero);;

type 'a monoid_add =
  {semigroup_add_monoid_add : 'a semigroup_add; zero_monoid_add : 'a zero};;

type 'a comm_monoid_add =
  {ab_semigroup_add_comm_monoid_add : 'a ab_semigroup_add;
    monoid_add_comm_monoid_add : 'a monoid_add};;

type 'a semiring_0 =
  {comm_monoid_add_semiring_0 : 'a comm_monoid_add;
    mult_zero_semiring_0 : 'a mult_zero; semiring_semiring_0 : 'a semiring};;

let monoid_add_int =
  ({semigroup_add_monoid_add = semigroup_add_int; zero_monoid_add = zero_int} :
    int monoid_add);;

let comm_monoid_add_int =
  ({ab_semigroup_add_comm_monoid_add = ab_semigroup_add_int;
     monoid_add_comm_monoid_add = monoid_add_int}
    : int comm_monoid_add);;

let semiring_0_int =
  ({comm_monoid_add_semiring_0 = comm_monoid_add_int;
     mult_zero_semiring_0 = mult_zero_int; semiring_semiring_0 = semiring_int}
    : int semiring_0);;

type 'a monoid_mult =
  {semigroup_mult_monoid_mult : 'a semigroup_mult;
    power_monoid_mult : 'a power};;

type 'a semiring_numeral =
  {monoid_mult_semiring_numeral : 'a monoid_mult;
    numeral_semiring_numeral : 'a numeral;
    semiring_semiring_numeral : 'a semiring};;

type 'a zero_neq_one =
  {one_zero_neq_one : 'a one; zero_zero_neq_one : 'a zero};;

type 'a semiring_1 =
  {semiring_numeral_semiring_1 : 'a semiring_numeral;
    semiring_0_semiring_1 : 'a semiring_0;
    zero_neq_one_semiring_1 : 'a zero_neq_one};;

let monoid_mult_int =
  ({semigroup_mult_monoid_mult = semigroup_mult_int;
     power_monoid_mult = power_int}
    : int monoid_mult);;

let semiring_numeral_int =
  ({monoid_mult_semiring_numeral = monoid_mult_int;
     numeral_semiring_numeral = numeral_int;
     semiring_semiring_numeral = semiring_int}
    : int semiring_numeral);;

let zero_neq_one_int =
  ({one_zero_neq_one = one_int; zero_zero_neq_one = zero_int} :
    int zero_neq_one);;

let semiring_1_int =
  ({semiring_numeral_semiring_1 = semiring_numeral_int;
     semiring_0_semiring_1 = semiring_0_int;
     zero_neq_one_semiring_1 = zero_neq_one_int}
    : int semiring_1);;

type nat = Zero_nat | Suc of nat;;

let rec equal_nata x0 x1 = match x0, x1 with Zero_nat, Suc x2 -> false
                     | Suc x2, Zero_nat -> false
                     | Suc x2, Suc y2 -> equal_nata x2 y2
                     | Zero_nat, Zero_nat -> true;;

type 'a equal = {equal : 'a -> 'a -> bool};;
let equal _A = _A.equal;;

let equal_nat = ({equal = equal_nata} : nat equal);;

type tactor = AProc of nat | AFlush of nat;;

type op = Read of nat * nat | WriteConst of nat * int |
  WriteRegAdd of nat * nat * int | Cas of nat * int * int * nat | Lock of nat |
  Unlock of nat | JumpIfZero of nat * nat | Fence;;

type tso_state =
  Make_tso_state of
    (nat -> nat) * (nat -> int) * (nat -> nat -> int) * (nat -> nat option) *
      (nat -> (nat * int) list);;

type state =
  Make_state of
    (nat -> nat) * (nat -> int) * (nat -> nat -> int) * (nat -> nat option);;

type resource = RLocal | RMem of nat | RMutex of nat;;

type 'a program_ext =
  Program_ext of nat * nat * nat * nat * (nat -> op list) * 'a;;

let rec eq _A a b = equal _A a b;;

let rec nth x0 x1 = match x0, x1 with x :: xs, Suc n -> nth xs n
              | x :: xs, Zero_nat -> x;;

let rec null = function [] -> true
               | x :: xs -> false;;

let rec fun_upd _A f a b = (fun x -> (if eq _A x a then b else f x));;

let rec plus_nat x0 n = match x0, n with Suc m, n -> plus_nat m (Suc n)
                   | Zero_nat, n -> n;;

let one_nat : nat = Suc Zero_nat;;

let rec nat_of_num
  = function Bit1 n -> (let m = nat_of_num n in Suc (plus_nat m m))
    | Bit0 n -> (let m = nat_of_num n in plus_nat m m)
    | One -> one_nat;;

let rec is_none = function Some x -> false
                  | None -> true;;

let rec gen_length n x1 = match n, x1 with n, x :: xs -> gen_length (Suc n) xs
                     | n, [] -> n;;

let rec equal_option _A x0 x1 = match x0, x1 with None, Some x2 -> false
                          | Some x2, None -> false
                          | Some x2, Some y2 -> eq _A x2 y2
                          | None, None -> true;;

let rec owner_of (Make_state (x1, x2, x3, x4)) = x4;;

let rec n_mutexes
  (Program_ext (n_procs, n_vars, n_regs, n_mutexes, code, more)) = n_mutexes;;

let rec n_vars
  (Program_ext (n_procs, n_vars, n_regs, n_mutexes, code, more)) = n_vars;;

let rec n_regs
  (Program_ext (n_procs, n_vars, n_regs, n_mutexes, code, more)) = n_regs;;

let rec less_nat m x1 = match m, x1 with m, Suc n -> less_eq_nat m n
                   | n, Zero_nat -> false
and less_eq_nat x0 n = match x0, n with Suc m, n -> less_nat m n
                  | Zero_nat, n -> true;;

let rec op_wf
  p a = (match a
          with Read (x, r) -> less_nat x (n_vars p) && less_nat r (n_regs p)
          | WriteConst (x, _) -> less_nat x (n_vars p)
          | WriteRegAdd (x, r, _) ->
            less_nat x (n_vars p) && less_nat r (n_regs p)
          | Cas (x, _, _, r) -> less_nat x (n_vars p) && less_nat r (n_regs p)
          | Lock m -> less_nat m (n_mutexes p)
          | Unlock m -> less_nat m (n_mutexes p)
          | JumpIfZero (r, _) -> less_nat r (n_regs p) | Fence -> true);;

let rec enabled_op
  pa p x2 s = match pa, p, x2, s with
    pa, p, Lock m, s -> op_wf pa (Lock m) && is_none (owner_of s m)
    | pa, p, Unlock m, s ->
        op_wf pa (Unlock m) && equal_option equal_nat (owner_of s m) (Some p)
    | pa, p, Read (v, va), s -> op_wf pa (Read (v, va))
    | pa, p, WriteConst (v, va), s -> op_wf pa (WriteConst (v, va))
    | pa, p, WriteRegAdd (v, va, vb), s -> op_wf pa (WriteRegAdd (v, va, vb))
    | pa, p, Cas (v, va, vb, vc), s -> op_wf pa (Cas (v, va, vb, vc))
    | pa, p, JumpIfZero (v, va), s -> op_wf pa (JumpIfZero (v, va))
    | pa, p, Fence, s -> op_wf pa Fence;;

let rec n_procs
  (Program_ext (n_procs, n_vars, n_regs, n_mutexes, code, more)) = n_procs;;

let rec size_list x = gen_length Zero_nat x;;

let rec pc_of (Make_state (x1, x2, x3, x4)) = x1;;

let rec code
  (Program_ext (n_procs, n_vars, n_regs, n_mutexes, code, more)) = code;;

let rec next_op
  pa p s =
    (if less_nat p (n_procs pa) && less_nat (pc_of s p) (size_list (code pa p))
      then Some (nth (code pa p) (pc_of s p)) else None);;

let rec update_owner_of
  x = (fun f (Make_state (x1, x2, x3, x4)) -> Make_state (x1, x2, x3, f x4)) x;;

let rec update_reg_of
  x = (fun f (Make_state (x1, x2, x3, a)) -> Make_state (x1, x2, f x3, a)) x;;

let rec update_mem_of
  x = (fun f (Make_state (x1, x2, a, b)) -> Make_state (x1, f x2, a, b)) x;;

let rec update_pc_of
  x = (fun f (Make_state (x1, a, b, c)) -> Make_state (f x1, a, b, c)) x;;

let rec equal_num x0 x1 = match x0, x1 with Bit0 x2, Bit1 x3 -> false
                    | Bit1 x3, Bit0 x2 -> false
                    | One, Bit1 x3 -> false
                    | Bit1 x3, One -> false
                    | One, Bit0 x2 -> false
                    | Bit0 x2, One -> false
                    | Bit1 x3, Bit1 y3 -> equal_num x3 y3
                    | Bit0 x2, Bit0 y2 -> equal_num x2 y2
                    | One, One -> true;;

let rec equal_int x0 x1 = match x0, x1 with Neg k, Neg l -> equal_num k l
                    | Neg k, Pos l -> false
                    | Neg k, Zero_int -> false
                    | Pos k, Neg l -> false
                    | Pos k, Pos l -> equal_num k l
                    | Pos k, Zero_int -> false
                    | Zero_int, Neg l -> false
                    | Zero_int, Pos l -> false
                    | Zero_int, Zero_int -> true;;

let rec reg_of (Make_state (x1, x2, x3, x4)) = x3;;

let rec mem_of (Make_state (x1, x2, x3, x4)) = x2;;

let rec exec_op
  p x1 s = match p, x1, s with
    p, Read (x, r), s ->
      update_reg_of
        (fun _ ->
          fun_upd equal_nat (reg_of s) p
            (fun_upd equal_nat (reg_of s p) r (mem_of s x)))
        (update_pc_of (fun _ -> fun_upd equal_nat (pc_of s) p (Suc (pc_of s p)))
          s)
    | p, WriteConst (x, v), s ->
        update_mem_of (fun _ -> fun_upd equal_nat (mem_of s) x v)
          (update_pc_of
            (fun _ -> fun_upd equal_nat (pc_of s) p (Suc (pc_of s p))) s)
    | p, WriteRegAdd (x, r, d), s ->
        update_mem_of
          (fun _ -> fun_upd equal_nat (mem_of s) x (plus_inta (reg_of s p r) d))
          (update_pc_of
            (fun _ -> fun_upd equal_nat (pc_of s) p (Suc (pc_of s p))) s)
    | p, Cas (x, e, n, r), s ->
        (if equal_int (mem_of s x) e
          then update_reg_of
                 (fun _ ->
                   fun_upd equal_nat (reg_of s) p
                     (fun_upd equal_nat (reg_of s p) r one_inta))
                 (update_mem_of (fun _ -> fun_upd equal_nat (mem_of s) x n)
                   (update_pc_of
                     (fun _ -> fun_upd equal_nat (pc_of s) p (Suc (pc_of s p)))
                     s))
          else update_reg_of
                 (fun _ ->
                   fun_upd equal_nat (reg_of s) p
                     (fun_upd equal_nat (reg_of s p) r Zero_int))
                 (update_pc_of
                   (fun _ -> fun_upd equal_nat (pc_of s) p (Suc (pc_of s p)))
                   s))
    | p, Lock m, s ->
        update_owner_of (fun _ -> fun_upd equal_nat (owner_of s) m (Some p))
          (update_pc_of
            (fun _ -> fun_upd equal_nat (pc_of s) p (Suc (pc_of s p))) s)
    | p, Unlock m, s ->
        update_owner_of (fun _ -> fun_upd equal_nat (owner_of s) m None)
          (update_pc_of
            (fun _ -> fun_upd equal_nat (pc_of s) p (Suc (pc_of s p))) s)
    | p, JumpIfZero (r, t), s ->
        update_pc_of
          (fun _ ->
            fun_upd equal_nat (pc_of s) p
              (if equal_int (reg_of s p r) Zero_int then t
                else Suc (pc_of s p)))
          s
    | p, Fence, s ->
        update_pc_of (fun _ -> fun_upd equal_nat (pc_of s) p (Suc (pc_of s p)))
          s;;

let rec step
  pa p s =
    (match next_op pa p s with None -> None
      | Some a ->
        (if enabled_op pa p a s then Some (exec_op p a s) else None));;

let rec run
  p s x2 = match p, s, x2 with p, s, [] -> Some s
    | pa, s, p :: ps ->
        (match step pa p s with None -> None | Some sa -> run pa sa ps);;

let rec tbuf_of (Make_tso_state (x1, x2, x3, x4, x5)) = x5;;

let rec towner_of (Make_tso_state (x1, x2, x3, x4, x5)) = x4;;

let rec tso_enabled_op
  pa p x2 s = match pa, p, x2, s with
    pa, p, Lock m, s ->
      op_wf pa (Lock m) && (is_none (towner_of s m) && null (tbuf_of s p))
    | pa, p, Unlock m, s ->
        op_wf pa (Unlock m) && equal_option equal_nat (towner_of s m) (Some p)
    | pa, p, Cas (x, e, n, r), s ->
        op_wf pa (Cas (x, e, n, r)) && null (tbuf_of s p)
    | pa, p, Fence, s -> null (tbuf_of s p)
    | pa, p, Read (v, va), s -> op_wf pa (Read (v, va))
    | pa, p, WriteConst (v, va), s -> op_wf pa (WriteConst (v, va))
    | pa, p, WriteRegAdd (v, va, vb), s -> op_wf pa (WriteRegAdd (v, va, vb))
    | pa, p, JumpIfZero (v, va), s -> op_wf pa (JumpIfZero (v, va));;

let rec tpc_of (Make_tso_state (x1, x2, x3, x4, x5)) = x1;;

let rec tso_next_op
  pa p s =
    (if less_nat p (n_procs pa) && less_nat (tpc_of s p) (size_list (code pa p))
      then Some (nth (code pa p) (tpc_of s p)) else None);;

let rec update_towner_of
  x = (fun f (Make_tso_state (x1, x2, x3, x4, a)) ->
        Make_tso_state (x1, x2, x3, f x4, a))
        x;;

let rec update_treg_of
  x = (fun f (Make_tso_state (x1, x2, x3, a, b)) ->
        Make_tso_state (x1, x2, f x3, a, b))
        x;;

let rec update_tmem_of
  x = (fun f (Make_tso_state (x1, x2, a, b, c)) ->
        Make_tso_state (x1, f x2, a, b, c))
        x;;

let rec update_tbuf_of
  x = (fun f (Make_tso_state (x1, x2, x3, x4, x5)) ->
        Make_tso_state (x1, x2, x3, x4, f x5))
        x;;

let rec update_tpc_of
  x = (fun f (Make_tso_state (x1, a, b, c, d)) ->
        Make_tso_state (f x1, a, b, c, d))
        x;;

let rec treg_of (Make_tso_state (x1, x2, x3, x4, x5)) = x3;;

let rec tmem_of (Make_tso_state (x1, x2, x3, x4, x5)) = x2;;

let rec latest_buf
  x0 uu = match x0, uu with [], uu -> None
    | (y, v) :: bs, x ->
        (match latest_buf bs x
          with None -> (if equal_nata y x then Some v else None)
          | Some a -> Some a);;

let rec tso_read
  s p x =
    (match latest_buf (tbuf_of s p) x with None -> tmem_of s x | Some v -> v);;

let rec tso_exec_op
  p x1 s = match p, x1, s with
    p, Read (x, r), s ->
      update_treg_of
        (fun _ ->
          fun_upd equal_nat (treg_of s) p
            (fun_upd equal_nat (treg_of s p) r (tso_read s p x)))
        (update_tpc_of
          (fun _ -> fun_upd equal_nat (tpc_of s) p (Suc (tpc_of s p))) s)
    | p, WriteConst (x, v), s ->
        update_tbuf_of
          (fun _ -> fun_upd equal_nat (tbuf_of s) p (tbuf_of s p @ [(x, v)]))
          (update_tpc_of
            (fun _ -> fun_upd equal_nat (tpc_of s) p (Suc (tpc_of s p))) s)
    | p, WriteRegAdd (x, r, d), s ->
        update_tbuf_of
          (fun _ ->
            fun_upd equal_nat (tbuf_of s) p
              (tbuf_of s p @ [(x, plus_inta (treg_of s p r) d)]))
          (update_tpc_of
            (fun _ -> fun_upd equal_nat (tpc_of s) p (Suc (tpc_of s p))) s)
    | p, Cas (x, e, n, r), s ->
        (if equal_int (tmem_of s x) e
          then update_treg_of
                 (fun _ ->
                   fun_upd equal_nat (treg_of s) p
                     (fun_upd equal_nat (treg_of s p) r one_inta))
                 (update_tmem_of (fun _ -> fun_upd equal_nat (tmem_of s) x n)
                   (update_tpc_of
                     (fun _ ->
                       fun_upd equal_nat (tpc_of s) p (Suc (tpc_of s p)))
                     s))
          else update_treg_of
                 (fun _ ->
                   fun_upd equal_nat (treg_of s) p
                     (fun_upd equal_nat (treg_of s p) r Zero_int))
                 (update_tpc_of
                   (fun _ -> fun_upd equal_nat (tpc_of s) p (Suc (tpc_of s p)))
                   s))
    | p, Lock m, s ->
        update_towner_of (fun _ -> fun_upd equal_nat (towner_of s) m (Some p))
          (update_tpc_of
            (fun _ -> fun_upd equal_nat (tpc_of s) p (Suc (tpc_of s p))) s)
    | p, Unlock m, s ->
        update_towner_of (fun _ -> fun_upd equal_nat (towner_of s) m None)
          (update_tpc_of
            (fun _ -> fun_upd equal_nat (tpc_of s) p (Suc (tpc_of s p))) s)
    | p, JumpIfZero (r, t), s ->
        update_tpc_of
          (fun _ ->
            fun_upd equal_nat (tpc_of s) p
              (if equal_int (treg_of s p r) Zero_int then t
                else Suc (tpc_of s p)))
          s
    | p, Fence, s ->
        update_tpc_of
          (fun _ -> fun_upd equal_nat (tpc_of s) p (Suc (tpc_of s p))) s;;

let rec tso_flush
  p s = (match tbuf_of s p with [] -> s
          | (x, v) :: bs ->
            update_tbuf_of (fun _ -> fun_upd equal_nat (tbuf_of s) p bs)
              (update_tmem_of (fun _ -> fun_upd equal_nat (tmem_of s) x v) s));;

let rec tso_step
  p actor s =
    (match actor
      with AProc pa ->
        (match tso_next_op p pa s with None -> None
          | Some a ->
            (if tso_enabled_op p pa a s then Some (tso_exec_op pa a s)
              else None))
      | AFlush pa ->
        (if less_nat pa (n_procs p) && not (null (tbuf_of s pa))
          then Some (tso_flush pa s) else None));;

let rec tso_run
  p s x2 = match p, s, x2 with p, s, [] -> Some s
    | p, s, actor :: w ->
        (match tso_step p actor s with None -> None
          | Some sa -> tso_run p sa w);;

let rec nat_suc x = Suc x;;

let nat_zero : nat = Zero_nat;;

let rec tso_enabled
  p actor s =
    (match actor
      with AProc pa ->
        (match tso_next_op p pa s with None -> false
          | Some a -> tso_enabled_op p pa a s)
      | AFlush pa -> less_nat pa (n_procs p) && not (null (tbuf_of s pa)));;

let rec all_interval_nat
  p i j = less_eq_nat j i || p i && all_interval_nat p (Suc i) j;;

let rec snd (x1, x2) = x2;;

let rec mk_program np nv nr nm c = Program_ext (np, nv, nr, nm, c, ());;

let rec is_write = function Read (uu, uv) -> false
                   | WriteConst (uw, ux) -> true
                   | WriteRegAdd (uy, uz, va) -> true
                   | Cas (vb, vc, vd, ve) -> true
                   | Lock vf -> true
                   | Unlock vg -> true
                   | JumpIfZero (vh, vi) -> false
                   | Fence -> false;;

let rec enabled
  pa p s =
    (match next_op pa p s with None -> false | Some a -> enabled_op pa p a s);;

let rec int_eq_exec x = equal_int x;;

let rec nat_eq_exec x = equal_nata x;;

let rec int_neg_exec x = uminus_int x;;

let rec finished_exec
  p s = all_interval_nat
          (fun pa -> equal_nata (pc_of s pa) (size_list (code p pa))) Zero_nat
          (n_procs p);;

let rec terminal_exec
  p s = all_interval_nat (fun pa -> not (enabled p pa s)) Zero_nat (n_procs p);;

let rec resource_of = function Read (x, uu) -> RMem x
                      | WriteConst (x, uv) -> RMem x
                      | WriteRegAdd (x, uw, ux) -> RMem x
                      | Cas (x, uy, uz, va) -> RMem x
                      | Lock m -> RMutex m
                      | Unlock m -> RMutex m
                      | JumpIfZero (vb, vc) -> RLocal
                      | Fence -> RLocal;;

let rec minus_nat m n = match m, n with Suc m, Suc n -> minus_nat m n
                    | Zero_nat, n -> Zero_nat
                    | m, Zero_nat -> m;;

let rec divmod_nat
  m n = (if equal_nata n Zero_nat || less_nat m n then (Zero_nat, m)
          else (let (q, a) = divmod_nat (minus_nat m n) n in (Suc q, a)));;

let rec equal_resource x0 x1 = match x0, x1 with RMem x2, RMutex x3 -> false
                         | RMutex x3, RMem x2 -> false
                         | RLocal, RMutex x3 -> false
                         | RMutex x3, RLocal -> false
                         | RLocal, RMem x2 -> false
                         | RMem x2, RLocal -> false
                         | RMutex x3, RMutex y3 -> equal_nata x3 y3
                         | RMem x2, RMem y2 -> equal_nata x2 y2
                         | RLocal, RLocal -> true;;

let rec conflict
  a b = not (equal_resource (resource_of a) RLocal) &&
          (not (equal_resource (resource_of b) RLocal) &&
            (equal_resource (resource_of a) (resource_of b) &&
              (is_write a || is_write b)));;

let initial_tso_state : tso_state
  = Make_tso_state
      ((fun _ -> Zero_nat), (fun _ -> Zero_int), (fun _ _ -> Zero_int),
        (fun _ -> None), (fun _ -> []));;

let rec of_nat_aux _A inc x1 i = match inc, x1, i with inc, Zero_nat, i -> i
                        | inc, Suc n, i -> of_nat_aux _A inc n (inc i);;

let rec of_nat _A
  n = of_nat_aux _A
        (fun i ->
          plus _A.semiring_numeral_semiring_1.numeral_semiring_numeral.semigroup_add_numeral.plus_semigroup_add
            i (one _A.semiring_numeral_semiring_1.numeral_semiring_numeral.one_numeral))
        n (zero _A.semiring_0_semiring_1.mult_zero_semiring_0.zero_mult_zero);;

let rec int_of_nat_exec x = of_nat semiring_1_int x;;

let spinlock_body : op list
  = [Cas (Zero_nat, Zero_int, one_inta, Zero_nat);
      JumpIfZero (Zero_nat, Zero_nat); Read (one_nat, one_nat);
      WriteRegAdd (one_nat, one_nat, one_inta);
      WriteConst (Zero_nat, Zero_int)];;

let prog_spinlock : unit program_ext
  = Program_ext
      (nat_of_num (Bit0 One), nat_of_num (Bit0 One), nat_of_num (Bit0 One),
        Zero_nat,
        (fun p ->
          (if less_nat p (nat_of_num (Bit0 One)) then spinlock_body else [])),
        ());;

let initial_state : state
  = Make_state
      ((fun _ -> Zero_nat), (fun _ -> Zero_int), (fun _ _ -> Zero_int),
        (fun _ -> None));;

let rec tso_finished_exec
  p s = all_interval_nat
          (fun pa -> equal_nata (tpc_of s pa) (size_list (code p pa))) Zero_nat
          (n_procs p) &&
          all_interval_nat (fun pa -> null (tbuf_of s pa)) Zero_nat
            (n_procs p);;

let rec tso_terminal_exec
  p s = all_interval_nat (fun pa -> not (tso_enabled p (AProc pa) s)) Zero_nat
          (n_procs p) &&
          all_interval_nat (fun pa -> null (tbuf_of s pa)) Zero_nat
            (n_procs p);;

let rec prog_spinlock_n
  n = Program_ext
        (n, nat_of_num (Bit0 One), nat_of_num (Bit0 One), Zero_nat,
          (fun p -> (if less_nat p n then spinlock_body else [])), ());;

let rec modulo_nat m n = snd (divmod_nat m n);;

let rec prog_mutex_cycle
  n = Program_ext
        (n, Zero_nat, Zero_nat, n,
          (fun p ->
            (if less_nat p n
              then [Lock p; Lock (modulo_nat (plus_nat p one_nat) n);
                     Unlock (modulo_nat (plus_nat p one_nat) n); Unlock p]
              else [])),
          ());;

let rec independent_ops a b = not (conflict a b);;

let prog_mutex_deadlock : unit program_ext
  = Program_ext
      (nat_of_num (Bit0 One), Zero_nat, Zero_nat, nat_of_num (Bit0 One),
        (fun p ->
          (if equal_nata p Zero_nat
            then [Lock Zero_nat; Lock one_nat; Unlock one_nat; Unlock Zero_nat]
            else (if equal_nata p one_nat
                   then [Lock one_nat; Lock Zero_nat; Unlock Zero_nat;
                          Unlock one_nat]
                   else []))),
        ());;

end;; (*struct Opdr*)
