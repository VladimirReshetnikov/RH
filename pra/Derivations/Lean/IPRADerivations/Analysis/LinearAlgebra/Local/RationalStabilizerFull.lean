import IPRADerivations.Analysis.LinearAlgebra.Local.RationalStabilizerStages
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPairedKernelClass
import IPRADerivations.Foundations.BoundedInduction

/-! # Full rank along the stabilizer computation

Every column of the ideal acts by an integral coordinate matrix.
Each successive congruence thus preserves integrality and full rank. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open RationalCosetCode (restriction_full weight_id)
open RationalIntegralAdjugate (weight subst_weight)
open RationalIntegralBlocks (integerRect subst_integerRect integer_identity)
open RationalLatticeBox (integer_column)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e d D A C j : PTm n}

theorem stage_full (ord : Γ ⊢[PRAAx] orderData E e d D)
    (a : Γ ⊢[PRAAx] fullIdeal E A d) (hc : Γ ⊢[PRAAx] le one C)
    (hj : Γ ⊢[PRAAx] le j d) :
    Γ ⊢[PRAAx] integerRect (stage E A d C j) d d ⋏ le one (weight (stage E A d C j) d) := by
  ipra_binduct_upto j using [subst_integerRect,subst_weight,subst_stage]
  · ipra_rw [stage_zero] using [subst_integerRect,subst_weight]
    exact .andI (integer_identity d) (le_congr (.eqRefl _) (weight_id d).eqSymm (le_refl one))
  · ipra_step [ih,hi] with [ord,a,hc,hj] using
      [subst_orderData,subst_fullIdeal,subst_integerRect,subst_weight,subst_stage]
    have bound := lt_of_lt_of_le hi hj
    have f := fullIdeal_factor ord a (integer_column a.andE₁ bound) (ideal_column ord a bound)
    ipra_rw [stage_succ] using [subst_integerRect,subst_weight]
    exact restriction_full ih.andE₁ ih.andE₂ f.andE₁ hc

#print axioms stage_full

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
