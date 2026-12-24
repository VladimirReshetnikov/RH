import IPRADerivations.Analysis.RationalArithmetic.FiniteProducts.Estimates.RationalCrossPrefix
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalComplementCross
import IPRADerivations.Foundations.GeneratedModels.WeightedDamping

/-! # Charging a rational product against weights on selected rows

On selected prefix rows the smaller multiplier is the exact power
of (d v + e)/((d+1)v). Elsewhere it suffices to bound the multiplier
by the corresponding term of the comparison product. -/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.Analysis.RationalFiniteProduct

open_ipra
open LeanProofs.IPRA.Foundations
open GeneratedModels (theory mem_neg_iff)
open ModelCompleteness (PRAModel)
open WeightedSelection (base factor inverseBody inverse_at selected mark weight)
open LeanProofs.IPRA.SumTactics (inst2_mul)
open GaussianEuclideanDistanceName (fraction)
open RationalArgmin (rationalLE rationalEq)
open RationalGaussianEmbedding (scalarZero scalarOne)

variable {M : PRAModel} {x : M.V} {J N y r : PTm 1}

def adjusted {n : ℕ} (f d v e r : PTm n) :=
  rationalEq (fraction (pw (d*v+e) r) (pw (succ d*v) r)) f

theorem weighted_prefix (F G U W V E : PTm 2) (cut : le N J ∈ theory M x)
    (rows : ∀ i, lt i J ∈ theory M x →
      (rationalLE scalarZero (inst2 F i y) ⋏ rationalLE (inst2 F i y) (inst2 G i y) ⋏
        rationalLE scalarOne (inst2 G i y)) ∈ theory M x)
    (pos : ∀ i, lt i N ∈ theory M x → le one (inst2 V i y) ∈ theory M x)
    (chosen : ∀ i, lt i N ∈ theory M x → selected M x W i y →
      adjusted (inst2 F i y) (inst2 (base U) i y) (inst2 V i y) (inst2 E i y) r ∈ theory M x) :
    cross (product F J y) (product G J y) (ap2 (prodF (inverseBody U W V E)) N y)
      (weight U W N y * ap2 (prodF V) N y) r ∈ theory M x := by
  have whole : cross (product F J y) (product G J y) (ap2 (prodF (inverseBody U W V E)) N y)
      (ap2 (prodF (factor U W*V)) N y) r ∈ theory M x := by
    refine cross_prefix F G _ _ cut ?_ ?_
    · intro i hi
      have h := rows i (ipra_fact [cut,hi] => lt_of_lt_of_le hi cut)
      rw [inverse_at,inst2_mul]
      have read : inst2 (factor U W) i y = inst2 (base U) i y + mark W i y := by
        simp only [factor,mark,inst2,PTm.subst_add,subst_eqb,PTm.subst_zero]
      rw [read]
      unfold mark
      by_cases hit : (inst2 W i y ≐ zero) ∈ theory M x
      · ipra_derive [hit,h,hv := pos i hi,value := chosen i hi hit]
        ipra_rw [eqb_of_eq hit,one_mul,← succ_eq_add_one] using [subst_cross]
        exact cross_of_fraction (Common.one_le_mul _ _ (Common.one_le_succ _) hv) h.andE₂.andE₂ value
      · ipra_derive [h,miss := mem_neg_iff.mpr hit]
        ipra_rw [eqb_of_ne miss,zero_mul,add_zero,add_zero] using [subst_cross]
        exact cross_same _ _ h.andE₁ h.andE₂.andE₁
    · intro i _ hi
      ipra_derive [h := rows i hi]
      exact cross_same _ _ h.andE₁ h.andE₂.andE₁
  ipra_derive [whole]
  exact cross_congr (.eqRefl _) (.eqRefl _) (.eqRefl _) (prod_mul_body (factor U W) V N y) whole

#print axioms weighted_prefix

end LeanProofs.IPRA.Analysis.RationalFiniteProduct
