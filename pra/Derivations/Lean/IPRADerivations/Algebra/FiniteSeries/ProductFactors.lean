import IPRADerivations.Algebra.FiniteSeries.Interchange
import IPRADerivations.Algebra.FiniteSeries.TupleProduct

/-! # Splitting products of pairs of truncated series -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem jet_product_mul (h f g : PTm 2) (q F R S N L z x y : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (split : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift L) ⟶
      inst2 h (var 0) (Syn.shift z) ≐
        jetMul (Syn.shift q) (Syn.shift F) (Syn.shift R) (Syn.shift S) (Syn.shift N)
          (inst2 f (var 0) (Syn.shift x)) (inst2 g (var 0) (Syn.shift y)))) :
    Γ ⊢[PRAAx] jetProduct h q F R S N L z ≐
      jetMul q F R S N (jetProduct f q F R S N L x) (jetProduct g q F R S N L y) := by
  ipra_induct_upto L using [subst_jetProduct,subst_jetMul]
  · refine (jet_product_zero _ _ _ _ _ _ _).eqTrans ?_
    exact ((jet_mul_congr _ _ _ _ _ (jet_product_zero _ _ _ _ _ _ _)
      (jet_product_zero _ _ _ _ _ _ _)).eqTrans (jet_unit_square _ _ _ _ _ hq hF hR)).eqSymm
  · ipra_step [ih,hi] with [hq,hF,hR] using [subst_jetProduct,subst_jetMul]
    refine (jet_product_succ _ _ _ _ _ _ _ _).eqTrans ?_
    refine (jet_mul_congr _ _ _ _ _ ih (split.allOpen.wk2.impE hi)).eqTrans ?_
    refine (jet_mul_interchange _ _ _ _ _ _ _ _ _ hq hF hR).eqTrans ?_
    exact (jet_mul_congr _ _ _ _ _ (jet_product_succ _ _ _ _ _ _ _ _)
      (jet_product_succ _ _ _ _ _ _ _ _)).eqSymm

theorem jet_power_mul (q F R S N A B m : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    Γ ⊢[PRAAx] jetPower q F R S N (jetMul q F R S N A B) m ≐
      jetMul q F R S N (jetPower q F R S N A m) (jetPower q F R S N B m) := by
  refine (jet_product_constant _ _ _ _ _ _ _).eqSymm.eqTrans ?_
  refine Prf.eqTrans ?_ (jet_mul_congr _ _ _ _ _ (jet_product_constant _ _ _ _ _ _ _)
    (jet_product_constant _ _ _ _ _ _ _))
  refine jet_product_mul _ _ _ _ _ _ _ _ _ _ _ _ hq hF hR ?_
  ipra_enter [_hi] using [subst_jetMul]
  exact .eqRefl _

#print axioms jet_product_mul
#print axioms jet_power_mul

end LeanProofs.IPRA.Algebra.FiniteSeries
