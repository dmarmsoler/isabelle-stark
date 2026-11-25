(*  Title:      FS_Program.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory FS_Program
  imports
  "HOL-Library.Tree" "HOL-Number_Theory.Number_Theory" "Berlekamp_Zassenhaus.Finite_Field" "Stark_Core.Hash_Monad" "Polynomial_Interpolation.Lagrange_Interpolation"
begin

setup \<open>Sign.root_path #> Sign.add_path "FS_Adversary_Model"\<close>

datatype ('f, 'a) fs_program =
    FS_Return 'a
  | FS_Fail
  | FS_Query "'f protocol_hash_input" "'f \<Rightarrow> ('f, 'a) fs_program"
  | FS_Sample "'a pmf" "'a \<Rightarrow> ('f, 'a) fs_program"

inductive fs_query_bound :: "nat \<Rightarrow> ('f, 'a) fs_program \<Rightarrow> bool"
where
  Return: "fs_query_bound q (FS_Return x)"
| Fail: "fs_query_bound q FS_Fail"
| Query: "(\<And>y. fs_query_bound q (k y)) \<Longrightarrow>
    fs_query_bound (Suc q) (FS_Query key k)"
| Sample: "finite (set_pmf d) \<Longrightarrow> (\<And>i. fs_query_bound q (k i)) \<Longrightarrow>
    fs_query_bound q (FS_Sample d k)"

end
