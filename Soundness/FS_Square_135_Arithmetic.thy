(*  Title:      FS_Square_135_Arithmetic.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory FS_Square_135_Arithmetic
  imports Complex_Main
begin

lemma fs_135_block:
 "(68/81::real)^16 \<le> 125/2048"
 by (simp add: power_divide)

lemma fs_135_blocks:
 "(125/2048::real)^40 \<le> 2/(5*2^160)"
 by (simp add: power_divide)

lemma fs_135_power:
 fixes x :: real
 assumes nonneg: "0\<le>x" and bound: "x\<le>68/81"
 shows "x^640\<le>2/(5*2^160)"
proof -
 have block: "x^16\<le>125/2048"
  by (rule order_trans[OF power_mono[OF bound nonneg] fs_135_block])
 have "(x^16)^40\<le>(125/2048::real)^40"
  by (rule power_mono[OF block]) (use nonneg in auto)
 then show ?thesis using fs_135_blocks by (simp add: power_mult[symmetric])
qed

end
