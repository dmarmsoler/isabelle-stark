(*  Title:      Polynomial_Root_Product_Bridge.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory Polynomial_Root_Product_Bridge
  imports
  "Stark_Core.Stark" "Polynomial_Products.Polynomial_Root_Products"
begin

lemma stark_root_factor:
  fixes r :: "'a::idom"
  shows "XP 1 - CP r = [:-r,1:]"
  by (simp add: XP_def CP_def monom_0 monom_Suc)

lemma stark_prod_roots:
  fixes roots :: "'a::idom list"
  shows "prod roots = poly_root_product roots"
  by (simp add: prod_def stark_root_factor poly_root_product_fold)

end
