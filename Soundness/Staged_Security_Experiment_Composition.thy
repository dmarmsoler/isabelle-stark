(*  Title:      Staged_Security_Experiment_Composition.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory Staged_Security_Experiment_Composition
  imports
  "Stark.Soundness_Core_Base"
begin

context soundness
begin

lemma sm_bind_get_ignore:
  "(get \<bind> (\<lambda>_. m)) = m"
  by (simp add: Prob_Monad.sm_bind_def Prob_Monad.get_def fun_eq_iff)

end

end
