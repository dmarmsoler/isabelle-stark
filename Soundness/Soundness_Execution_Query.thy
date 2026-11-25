(*  Title:      Soundness_Execution_Query.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory Soundness_Execution_Query
  imports
  "Stark.Soundness_Core_Base"
begin

context soundness
begin

lemma throw_no_outcome:
  "Some (x,t)\<notin>set_pmf (throw s)"
  by simp

definition fri_layer_opening_finish
  where
    "fri_layer_opening_finish b f i x len pw xp xp_path xn xn_path =
      do {
        assert (xp = x);
        ap \<leftarrow> check_authentication_path len i xp xp_path;
        assert (ap = f);
        let sidx = (i + len div 2) mod len;
        ap \<leftarrow> check_authentication_path len sidx xn xn_path;
        assert (ap = f);
        let gp = (xp + xn) div 2;
        let hp = (xp - xn) div (2*((h^i) * shift)^pw);
        let x = gp + b * hp;
        return (i mod (len div 2), x, len div 2, pw+pw)
      }"

end

end
