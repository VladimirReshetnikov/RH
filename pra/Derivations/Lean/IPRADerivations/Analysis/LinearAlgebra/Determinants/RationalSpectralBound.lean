import IPRADerivations.Analysis.Inequalities.NonnegativeArithmetic.RationalNonnegativePowerOrder
import IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalDeterminantAction
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCosetVolume
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCyclicAction
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalEmbeddedRadius
import IPRADerivations.Foundations.BoundedInductTactic
import IPRADerivations.Foundations.DyadicGain

/-! # Bounding an integral determinant by one matrix power

If the entries of A^k have magnitude at most B r^k, the determinant
bound costs a factor (m B)^m in dimension m. At any positive exponent
where this factor is at most 2^k, taking the k-th root gives 2 r^m.
The choice k = (m B)^m works for every positive m and B. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 13000

namespace LeanProofs.IPRA.Analysis.RationalSpectralBound

open_ipra
open LeanProofs.IPRA.Foundations.DyadicGain (amplitude_absorb)
open RationalCosetCode (weight_id weight_mul)
open RationalCyclicAction (power subst_power power_zero power_succ)
open RationalDeterminantAction (det_bound)
open RationalDeterminantPrimeIntegral (determinant_denominator_one)
open RationalEmbeddedLength (entries)
open RationalGaussianEmbedding (bounded_embed_iff)
open RationalIntegralAdjugate (weight subst_weight)
open RationalIntegralBlocks (integerRect subst_integerRect integer_identity integer_mul)
open RationalNonnegativePowerOrder (natural_power_order_reflect)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A m J B r k : PTm n}

theorem weight_power (k : PTm n) (ha : Γ ⊢[PRAAx] integerRect A m m) :
    Γ ⊢[PRAAx] integerRect (power A m k) m m ⋏
      weight (power A m k) m ≐ pw (weight A m) k := by
  ipra_binduct k using [subst_integerRect,subst_power,subst_weight,pw]
  · ipra_rw* [power_zero] using [subst_integerRect,subst_weight]
    exact .andI (integer_identity _) ((weight_id _).eqTrans (pw_zero _).eqSymm)
  · ipra_step [ih] with [ha] using [subst_integerRect,subst_power,subst_weight,pw]
    ipra_rw* [power_succ] using [subst_integerRect,subst_weight]
    refine .andI (integer_mul ha ih.andE₁) ((weight_mul ha ih.andE₁).eqSymm.eqTrans ?_)
    exact (mul_comm _ _).eqTrans ((congrMul ih.andE₂ (.eqRefl _)).eqTrans (pw_succ _ _).eqSymm)

theorem weight_bound (ha : Γ ⊢[PRAAx] integerRect A m m)
    (h : Γ ⊢[PRAAx] entries A m m J) :
    Γ ⊢[PRAAx] le (weight A m) (pw (m*J) m) := by
  have cap := (bounded_embed_iff _ _ (le_refl one)).iffMp (det_bound (le_refl m) h)
  have den := determinant_denominator_one A m ha
  exact le_congr (Common.mul_one_right _)
    ((congrMul (.eqRefl _) den).eqTrans (Common.mul_one_right _)) cap

theorem bound_of_power (ha : Γ ⊢[PRAAx] integerRect A m m)
    (hk : Γ ⊢[PRAAx] le one k) (cost : Γ ⊢[PRAAx] le (pw (m*B) m) (pw two k))
    (h : Γ ⊢[PRAAx] entries (power A m k) m m (B*pw r k)) :
    Γ ⊢[PRAAx] le (weight A m) (two*pw r m) := by
  have p := weight_power k ha
  have swap : Γ ⊢[PRAAx] pw (pw r k) m ≐ pw (pw r m) k :=
    (pw_pow r k m).eqTrans ((congrAp2 powF (mul_comm k m) (.eqRefl r)).eqTrans (pw_pow r m k).eqSymm)
  have split : Γ ⊢[PRAAx] pw (m*(B*pw r k)) m ≐ pw (m*B) m * pw (pw r m) k :=
    (congrAp2 powF (.eqRefl m) (mul_assoc _ _ _).eqSymm).eqTrans
      ((pw_mul_bases _ _ _).eqTrans (congrMul (.eqRefl _) swap))
  exact natural_power_order_reflect _ _ _ hk
    (le_trans (le_congr p.andE₂ split (weight_bound p.andE₁ h))
      (le_congr (.eqRefl _) (pw_mul_bases _ _ _).eqSymm (mul_le_mul_right _ cost)))

theorem spectral_bound (A m B r : PTm n) (ha : Γ ⊢[PRAAx] integerRect A m m)
    (hm : Γ ⊢[PRAAx] le one m) (hb : Γ ⊢[PRAAx] le one B)
    (h : let k := pw (m*B) m
      Γ ⊢[PRAAx] entries (power A m k) m m (B*pw r k)) :
    Γ ⊢[PRAAx] le (weight A m) (two*pw r m) :=
  bound_of_power ha (pw_one_le (Common.one_le_mul _ _ hm hb) m) (amplitude_absorb _) h

#print axioms weight_power
#print axioms weight_bound
#print axioms bound_of_power
#print axioms spectral_bound

end LeanProofs.IPRA.Analysis.RationalSpectralBound
