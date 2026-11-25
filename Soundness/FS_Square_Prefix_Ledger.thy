(*  Title:      FS_Square_Prefix_Ledger.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory FS_Square_Prefix_Ledger
  imports Soundness_Square_Weighted_Ledger
begin

definition square_fs_prefix_ledger :: "nat \<Rightarrow> nat \<Rightarrow> real" where
 "square_fs_prefix_ledger F Q =
   real(10613*Q^2+2470872425*Q+8773058386762)/(2*real F) +
   (real Q+914610)*(square_modulo_base F 54953^640 + 2*square_modulo_base F 54954^640)"

end
