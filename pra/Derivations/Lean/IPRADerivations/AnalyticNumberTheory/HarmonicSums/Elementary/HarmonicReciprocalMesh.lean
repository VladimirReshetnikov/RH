import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalLowerMesh
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.Elementary.HarmonicDyadicMesh
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.Elementary.HarmonicReciprocalDeletion

/-! # A lower estimate from the sizes of the first surviving rows

On the first 2^k rows compare C·2^k/u(i) with the integer part of
2^k/(i+1). Beyond those rows the integer part vanishes. The remaining
rows need only contribute nonnegative weights. -/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.AnalyticNumberTheory.HarmonicSieve

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory mem_or_iff)
open GaussianEuclideanDistanceName (fraction fraction_order)
open GaussianRationalSyntheticBounds (natCode_nonnegative)
open RationalArgmin (rationalLE rationalLE_congr)
open RationalArithmetic (multiply multiply_monotone)
open RationalDivision (multiply_rationalEq_congr multiply_eq_zero_right rationalEq_refl)
open RationalFiniteSum (sum sum_mesh_le)
open RationalGaussianEmbedding (scalarZero)
open RationalMask (pick)
open RationalNonnegativePowers (nat_mul_fraction fraction_congr)
open RationalOrderLaws (rationalLE_of_rationalEq_left)

variable {M : PRAModel} {x : M.V}

private theorem mesh_row {P : Prop} {a u i C F : PTm 1} (hu : le one u ∈ theory M x)
    (entry : pick M x P a (fraction one u))
    (early : lt i F ∈ theory M x → P ∧ le u (C * succ i) ∈ theory M x) :
    rationalLE (fraction (quo F (succ i)) one) (multiply (fraction (C*F) one) a) ∈ theory M x := by
  have cases : (lt i F ⋎ le F i) ∈ theory M x := by ipra_derive []; exact lt_or_le _ _
  rcases mem_or_iff.mp cases with hi|late
  · obtain ⟨live,cap⟩ := early hi
    ipra_derive [hu,cap,read := entry.1 live]
    have e := (multiply_rationalEq_congr (rationalEq_refl (fraction (C*F) one)) read).eqTrans
      (nat_mul_fraction hu (Common.mul_one_right _))
    refine rationalLE_congr (.eqRefl _) e.eqSymm (fraction_order _ _ _ _ (le_refl _) hu ?_)
    refine le_trans (mul_le_mul_right _ cap) ?_
    exact le_congr (mul_assoc C _ _).eqSymm (Common.mul_one_right _).eqSymm
      (mul_le_mul_left C (Division.mul_quo_le (.eqRefl _)))
  · have pos : rationalLE scalarZero (fraction one u) ∈ theory M x := by
      ipra_derive [hu]
      exact fraction_order zero one one u (le_refl _) hu
        (le_congr (mul_zero _).eqSymm (.eqRefl _) (zero_le _))
    ipra_derive [late,h := entry.interval pos]
    have small := Division.quo_lt_of_lt_mul (.eqRefl (succ i))
      (lt_congr (.eqRefl _) (Common.mul_one_right _).eqSymm (Order.lt_succ_of_le late))
    have off := le_antisymm (Order.le_of_lt_succ small) (zero_le _)
    refine rationalLE_congr ?_ (.eqRefl _) (multiply_monotone _ _ _ (natCode_nonnegative (C*F)) h.andE₁)
    exact (multiply_eq_zero_right (rationalEq_refl scalarZero)).eqTrans
      (fraction_congr off.eqSymm (.eqRefl _))

theorem reciprocalList.growth {u stop G : PTm 2} {N t s k C W D : PTm 1}
    (list : reciprocalList M x u stop G N t s)
    (hd : le one D ∈ theory M x) (long : le (pw two k) N ∈ theory M x)
    (size : ∀ l, lt l N ∈ theory M x → le one (inst2 u l (var 0)) ∈ theory M x)
    (early : ∀ l, lt l (pw two k) ∈ theory M x →
      lt t (inst2 stop l (var 0)) ∈ theory M x ∧ le (inst2 u l (var 0)) (C * succ l) ∈ theory M x)
    (bound : rationalLE s (fraction W D) ∈ theory M x) :
    le ((two + k) * D) (two * C * W) ∈ theory M x := by
  have major : rationalLE (sum G N (var 0)) (fraction W D) ∈ theory M x :=
    ipra_fact [h := list.1,bound] => rationalLE_of_rationalEq_left h bound
  have total : le (Harmonic.S N (pw two k) * D) (C * pw two k * W) ∈ theory M x := by
    refine sum_mesh_le (H := Harmonic.hB) hd ?_ major
    intro i hi
    rw [Harmonic.inst2_h]
    exact mesh_row (size i hi) (list.2 i hi) (early i)
  exact ipra_fact [long,total] => dyadic_mesh long total

#print axioms reciprocalList.growth

end LeanProofs.IPRA.AnalyticNumberTheory.HarmonicSieve
