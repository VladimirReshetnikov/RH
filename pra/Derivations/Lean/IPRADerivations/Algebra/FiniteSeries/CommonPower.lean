import IPRADerivations.Algebra.FiniteSeries.ProductFactors
import IPRADerivations.Algebra.FiniteSeries.WeightedProduct

/-! # Extract a common multiplicity from a product of truncated series -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem jet_unit_power (q F R S N a : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    Γ ⊢[PRAAx] jetPower q F R S N (jetUnit q F R S N) a ≐ jetUnit q F R S N := by
  ipra_induct a using [subst_jetPower,subst_jetUnit]
  · exact jet_power_zero _ _ _ _ _ _
  · ipra_step [ih] with [hq,hF,hR] using [subst_jetPower,subst_jetUnit]
    refine (jet_power_succ _ _ _ _ _ _ _).eqTrans ?_
    exact (jet_mul_congr _ _ _ _ _ ih (.eqRefl _)).eqTrans (jet_unit_square _ _ _ _ _ hq hF hR)

theorem weighted_product_constant (f : PTm 2) (q F R S N m W x a : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (weights : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      entry (Syn.shift W) (var 0) ≐ Syn.shift a)) :
    Γ ⊢[PRAAx] weightedProduct f q F R S N m W x ≐
      jetPower q F R S N (jetProduct f q F R S N m x) a := by
  ipra_induct_upto m using [subst_weightedProduct,subst_jetPower,subst_jetProduct]
  · refine (weighted_product_zero _ _ _ _ _ _ _ _).eqTrans ?_
    exact ((jet_power_congr _ _ _ _ _ (jet_product_zero _ _ _ _ _ _ _) (.eqRefl _)).eqTrans
      (jet_unit_power _ _ _ _ _ _ hq hF hR)).eqSymm
  · ipra_step [ih,hi] with [hq,hF,hR] using [subst_weightedProduct,subst_jetPower,subst_jetProduct]
    refine (weighted_product_succ _ _ _ _ _ _ _ _ _).eqTrans ?_
    refine Prf.eqTrans ?_ (jet_power_congr _ _ _ _ _ (jet_product_succ _ _ _ _ _ _ _ _)
      (.eqRefl _)).eqSymm
    refine Prf.eqTrans ?_ (jet_power_mul _ _ _ _ _ _ _ _ hq hF hR).eqSymm
    exact jet_mul_congr _ _ _ _ _ ih
      (jet_power_congr _ _ _ _ _ (.eqRefl _) (weights.allOpen.wk2.impE hi))

#print axioms jet_unit_power
#print axioms weighted_product_constant

end LeanProofs.IPRA.Algebra.FiniteSeries
