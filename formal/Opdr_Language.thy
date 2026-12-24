theory Opdr_Language
  imports Main
begin

text \<open>
  Sequential-consistency fragment of the language implemented in \<open>src/main.rs\<close>.
  TSO store buffers and flush actors are left for a later stage.
\<close>

type_synonym pid = nat
type_synonym var = nat
type_synonym reg = nat
type_synonym mutex = nat
type_synonym val = int
type_synonym pct = nat

datatype op =
    Read var reg
  | WriteConst var val
  | WriteRegAdd var reg val
  | Cas var val val reg
  | Lock mutex
  | Unlock mutex
  | JumpIfZero reg pct
  | Fence

datatype resource = RLocal | RMem var | RMutex mutex

fun resource_of :: "op \<Rightarrow> resource" where
  "resource_of (Read x _) = RMem x"
| "resource_of (WriteConst x _) = RMem x"
| "resource_of (WriteRegAdd x _ _) = RMem x"
| "resource_of (Cas x _ _ _) = RMem x"
| "resource_of (Lock m) = RMutex m"
| "resource_of (Unlock m) = RMutex m"
| "resource_of (JumpIfZero _ _) = RLocal"
| "resource_of Fence = RLocal"

fun is_write :: "op \<Rightarrow> bool" where
  "is_write (Read _ _) = False"
| "is_write (WriteConst _ _) = True"
| "is_write (WriteRegAdd _ _ _) = True"
| "is_write (Cas _ _ _ _) = True"
| "is_write (Lock _) = True"
| "is_write (Unlock _) = True"
| "is_write (JumpIfZero _ _) = False"
| "is_write Fence = False"

record program =
  n_procs :: nat
  n_vars :: nat
  n_regs :: nat
  n_mutexes :: nat
  code :: "pid \<Rightarrow> op list"

definition op_wf :: "program \<Rightarrow> op \<Rightarrow> bool" where
  "op_wf P a \<longleftrightarrow>
     (case a of
        Read x r \<Rightarrow> x < n_vars P \<and> r < n_regs P
      | WriteConst x _ \<Rightarrow> x < n_vars P
      | WriteRegAdd x r _ \<Rightarrow> x < n_vars P \<and> r < n_regs P
      | Cas x _ _ r \<Rightarrow> x < n_vars P \<and> r < n_regs P
      | Lock m \<Rightarrow> m < n_mutexes P
      | Unlock m \<Rightarrow> m < n_mutexes P
      | JumpIfZero r _ \<Rightarrow> r < n_regs P
      | Fence \<Rightarrow> True)"

definition program_wf :: "program \<Rightarrow> bool" where
  "program_wf P \<longleftrightarrow>
     n_procs P > 0 \<and>
     (\<forall>p < n_procs P. \<forall>a \<in> set (code P p). op_wf P a)"

lemma resource_of_local_iff:
  "resource_of a = RLocal \<longleftrightarrow> (\<exists>r t. a = JumpIfZero r t) \<or> a = Fence"
  by (cases a) auto

lemma is_write_local:
  "resource_of a = RLocal \<Longrightarrow> \<not> is_write a"
  by (cases a) auto

end
