module Opdr = Opdr_export.Opdr

(* Exhaustive exploration of the exported Isabelle semantics.
   The driver enumerates every interleaving up to the same depth bound as
   the Rust checker and reports finished traces, invariant bugs, deadlocks
   and bound cuts. Trace counts need not match the Rust search: this driver
   is exhaustive, while the checker uses sleep sets and wakeup trees. *)

let rec nat_of_int n =
  if n <= 0 then Opdr.nat_zero else Opdr.nat_suc (nat_of_int (n - 1))

let iz_of_int n =
  let rec pos k =
    if k <= 0 then Opdr.int_of_nat_exec Opdr.nat_zero
    else
      (* 1 + ... built by converting a unary nat *)
      Opdr.int_of_nat_exec (nat_of_int k)
  in
  if n >= 0 then pos n else Opdr.int_neg_exec (pos (- n))

let ieq = Opdr.int_eq_exec

let program_of_lists n_vars n_regs n_mutexes threads =
  let n = List.length threads in
  let ids = Array.init n nat_of_int in
  let code p =
    let rec find i =
      if i >= n then []
      else if Opdr.nat_eq_exec p ids.(i) then List.nth threads i
      else find (i + 1)
    in
    find 0
  in
  Opdr.mk_program (nat_of_int n) (nat_of_int n_vars) (nat_of_int n_regs)
    (nat_of_int n_mutexes) code

type stats = {
  mutable traces : int;
  mutable bugs : int;
  mutable deadlocks : int;
  mutable pruned : int;
  mutable bug_obs : string list;
  mutable finished_obs : string list;
}

let empty_stats () =
  { traces = 0; bugs = 0; deadlocks = 0; pruned = 0; bug_obs = []; finished_obs = [] }

let rec int_of_iz v =
  (* Observations are printed only for the small values that appear in the tests. *)
  let rec up k candidate =
    if k > 8 then "?"
    else if Opdr.int_eq_exec v candidate then string_of_int k
    else if Opdr.int_eq_exec v (Opdr.int_neg_exec candidate) then string_of_int (- k)
    else up (k + 1) (Opdr.int_of_nat_exec (nat_of_int (k + 1)))
  in
  if Opdr.int_eq_exec v (Opdr.int_of_nat_exec Opdr.nat_zero) then "0" else up 1 (iz_of_int 1)

let show_obs mem regs =
  let mem_s =
    String.concat "," (Array.to_list (Array.map int_of_iz mem))
  in
  let regs_s =
    String.concat ";"
      (Array.to_list
         (Array.map
            (fun row -> String.concat "," (Array.to_list (Array.map int_of_iz row)))
            regs))
  in
  "mem=[" ^ mem_s ^ "] regs=[" ^ regs_s ^ "]"

let rec fold_upto i n f =
  if i >= n then ()
  else (
    f i;
    fold_upto (i + 1) n f)

let sc_obs prog st n_vars n_regs =
  let np_nat = Opdr.n_procs prog in
  let mem = Array.init n_vars (fun x -> Opdr.mem_of st (nat_of_int x)) in
  let regs = ref [||] in
  let acc = ref [] in
  let rec walk p =
    if Opdr.nat_eq_exec p np_nat then ()
    else (
      let row = Array.init n_regs (fun r -> Opdr.reg_of st p (nat_of_int r)) in
      acc := row :: !acc;
      walk (Opdr.nat_suc p))
  in
  walk Opdr.nat_zero;
  regs := Array.of_list (List.rev !acc);
  (mem, !regs)

let tso_obs prog st n_vars n_regs =
  let np_nat = Opdr.n_procs prog in
  let mem = Array.init n_vars (fun x -> Opdr.tmem_of st (nat_of_int x)) in
  let acc = ref [] in
  let rec walk p =
    if Opdr.nat_eq_exec p np_nat then ()
    else (
      let row = Array.init n_regs (fun r -> Opdr.treg_of st p (nat_of_int r)) in
      acc := row :: !acc;
      walk (Opdr.nat_suc p))
  in
  walk Opdr.nat_zero;
  (mem, Array.of_list (List.rev !acc))

let rec explore_sc stats fuel prog st n_vars n_regs inv =
  if Opdr.terminal_exec prog st then (
    if Opdr.finished_exec prog st then (
      stats.traces <- stats.traces + 1;
      let mem, regs = sc_obs prog st n_vars n_regs in
      stats.finished_obs <- show_obs mem regs :: stats.finished_obs;
      if not (inv mem regs) then (
        stats.bugs <- stats.bugs + 1;
        stats.bug_obs <- show_obs mem regs :: stats.bug_obs))
    else stats.deadlocks <- stats.deadlocks + 1)
  else if fuel = 0 then stats.pruned <- stats.pruned + 1
  else
    let rec walk p =
      if Opdr.nat_eq_exec p (Opdr.n_procs prog) then ()
      else (
        (match Opdr.step prog p st with
        | None -> ()
        | Some st' -> explore_sc stats (fuel - 1) prog st' n_vars n_regs inv);
        walk (Opdr.nat_suc p))
    in
    walk Opdr.nat_zero

let rec explore_tso stats fuel prog st n_vars n_regs inv =
  if Opdr.tso_terminal_exec prog st then (
    if Opdr.tso_finished_exec prog st then (
      stats.traces <- stats.traces + 1;
      let mem, regs = tso_obs prog st n_vars n_regs in
      stats.finished_obs <- show_obs mem regs :: stats.finished_obs;
      if not (inv mem regs) then (
        stats.bugs <- stats.bugs + 1;
        stats.bug_obs <- show_obs mem regs :: stats.bug_obs))
    else stats.deadlocks <- stats.deadlocks + 1)
  else if fuel = 0 then stats.pruned <- stats.pruned + 1
  else
    let rec walk p =
      if Opdr.nat_eq_exec p (Opdr.n_procs prog) then ()
      else (
        (match Opdr.tso_step prog (Opdr.AProc p) st with
        | None -> ()
        | Some st' -> explore_tso stats (fuel - 1) prog st' n_vars n_regs inv);
        (match Opdr.tso_step prog (Opdr.AFlush p) st with
        | None -> ()
        | Some st' -> explore_tso stats (fuel - 1) prog st' n_vars n_regs inv);
        walk (Opdr.nat_suc p))
    in
    walk Opdr.nat_zero

let print_case name stats =
  Printf.printf "CASE %s traces=%d bugs=%d deadlocks=%d pruned=%d\n" name
    stats.traces stats.bugs stats.deadlocks stats.pruned;
  List.iter (fun obs -> Printf.printf "BUG %s %s\n" name obs)
    (List.sort_uniq String.compare stats.bug_obs);
  List.iter (fun obs -> Printf.printf "OBS %s %s\n" name obs)
    (List.sort_uniq String.compare stats.finished_obs)

let run_sc name threads n_vars n_regs n_mutexes fuel inv =
  let prog = program_of_lists n_vars n_regs n_mutexes threads in
  let stats = empty_stats () in
  explore_sc stats fuel prog Opdr.initial_state n_vars n_regs inv;
  print_case name stats

let run_tso name threads n_vars n_regs n_mutexes fuel inv =
  let prog = program_of_lists n_vars n_regs n_mutexes threads in
  let stats = empty_stats () in
  explore_tso stats fuel prog Opdr.initial_tso_state n_vars n_regs inv;
  print_case name stats

let spinlock_thread =
  [
    Opdr.Cas (nat_of_int 0, iz_of_int 0, iz_of_int 1, nat_of_int 0);
    Opdr.JumpIfZero (nat_of_int 0, nat_of_int 0);
    Opdr.Read (nat_of_int 1, nat_of_int 1);
    Opdr.WriteRegAdd (nat_of_int 1, nat_of_int 1, iz_of_int 1);
    Opdr.WriteConst (nat_of_int 0, iz_of_int 0);
  ]

let () =
  run_sc "racy_increment"
    [
      [
        Opdr.Read (nat_of_int 0, nat_of_int 0);
        Opdr.WriteRegAdd (nat_of_int 0, nat_of_int 0, iz_of_int 1);
      ];
      [
        Opdr.Read (nat_of_int 0, nat_of_int 0);
        Opdr.WriteRegAdd (nat_of_int 0, nat_of_int 0, iz_of_int 1);
      ];
    ]
    1 1 0 8
    (fun mem _ -> ieq mem.(0) (iz_of_int 2));
  run_sc "mutex_increment"
    [
      [
        Opdr.Lock (nat_of_int 0);
        Opdr.Read (nat_of_int 0, nat_of_int 0);
        Opdr.WriteRegAdd (nat_of_int 0, nat_of_int 0, iz_of_int 1);
        Opdr.Unlock (nat_of_int 0);
      ];
      [
        Opdr.Lock (nat_of_int 0);
        Opdr.Read (nat_of_int 0, nat_of_int 0);
        Opdr.WriteRegAdd (nat_of_int 0, nat_of_int 0, iz_of_int 1);
        Opdr.Unlock (nat_of_int 0);
      ];
    ]
    1 1 1 16
    (fun mem _ -> ieq mem.(0) (iz_of_int 2));
  run_sc "mutex_deadlock"
    [
      [
        Opdr.Lock (nat_of_int 0);
        Opdr.Lock (nat_of_int 1);
        Opdr.Unlock (nat_of_int 1);
        Opdr.Unlock (nat_of_int 0);
      ];
      [
        Opdr.Lock (nat_of_int 1);
        Opdr.Lock (nat_of_int 0);
        Opdr.Unlock (nat_of_int 0);
        Opdr.Unlock (nat_of_int 1);
      ];
    ]
    0 0 2 16 (fun _ _ -> true);
  run_sc "unlock_requires_owner"
    [
      [ Opdr.Lock (nat_of_int 0); Opdr.Unlock (nat_of_int 0) ];
      [ Opdr.Unlock (nat_of_int 0) ];
    ]
    0 0 1 8 (fun _ _ -> true);
  run_sc "spinlock" [ spinlock_thread; spinlock_thread ] 2 2 0 20
    (fun mem _ -> ieq mem.(1) (iz_of_int 2));
  run_sc "store_buffering_sc"
    [
      [
        Opdr.WriteConst (nat_of_int 0, iz_of_int 1);
        Opdr.Read (nat_of_int 1, nat_of_int 0);
      ];
      [
        Opdr.WriteConst (nat_of_int 1, iz_of_int 1);
        Opdr.Read (nat_of_int 0, nat_of_int 0);
      ];
    ]
    2 1 0 8
    (fun _ regs -> not (ieq regs.(0).(0) (iz_of_int 0) && ieq regs.(1).(0) (iz_of_int 0)));
  run_tso "store_buffering_tso"
    [
      [
        Opdr.WriteConst (nat_of_int 0, iz_of_int 1);
        Opdr.Read (nat_of_int 1, nat_of_int 0);
      ];
      [
        Opdr.WriteConst (nat_of_int 1, iz_of_int 1);
        Opdr.Read (nat_of_int 0, nat_of_int 0);
      ];
    ]
    2 1 0 20
    (fun _ regs -> not (ieq regs.(0).(0) (iz_of_int 0) && ieq regs.(1).(0) (iz_of_int 0)));
  run_tso "tso_forward"
    [
      [
        Opdr.WriteConst (nat_of_int 0, iz_of_int 1);
        Opdr.Read (nat_of_int 0, nat_of_int 0);
      ];
    ]
    1 1 0 8
    (fun _ regs -> ieq regs.(0).(0) (iz_of_int 1));
  run_tso "tso_message"
    [
      [
        Opdr.WriteConst (nat_of_int 0, iz_of_int 1);
        Opdr.WriteConst (nat_of_int 1, iz_of_int 1);
      ];
      [
        Opdr.Read (nat_of_int 1, nat_of_int 0);
        Opdr.Read (nat_of_int 0, nat_of_int 1);
      ];
    ]
    2 2 0 16
    (fun _ regs -> not (ieq regs.(1).(0) (iz_of_int 1) && ieq regs.(1).(1) (iz_of_int 0)));
  run_sc "partial_wakeup"
    [
      [
        Opdr.WriteConst (nat_of_int 0, iz_of_int 1);
        Opdr.Read (nat_of_int 0, nat_of_int 0);
        Opdr.WriteConst (nat_of_int 1, iz_of_int 1);
      ];
      [
        Opdr.WriteConst (nat_of_int 1, iz_of_int 1);
        Opdr.Read (nat_of_int 1, nat_of_int 0);
        Opdr.Read (nat_of_int 0, nat_of_int 1);
      ];
      [
        Opdr.WriteConst (nat_of_int 1, iz_of_int 1);
        Opdr.WriteConst (nat_of_int 0, iz_of_int 1);
        Opdr.Read (nat_of_int 1, nat_of_int 0);
      ];
    ]
    2 2 0 16 (fun _ _ -> true)
