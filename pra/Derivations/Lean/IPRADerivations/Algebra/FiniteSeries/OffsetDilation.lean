import IPRADerivations.Algebra.FiniteSeries.DegreeWeights
import IPRADerivations.Algebra.FiniteSeries.Order
import IPRADerivations.Foundations.SequenceEntries

/-! # Homogeneous scaling above a specified order

In degree j apply the scalar p^(j−a), with truncated subtraction.
When the input vanishes below a, only the ordinary differences occur
on the support of its nonzero coefficients. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_eq_of_entries)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def offsetDilation (q F d U p a A : PTm n) :=
  degreeWeights (pw (fstT (var 1)) (monus (var 0) (sndT (var 1)))) q F d U A (pairT p a)
omit [Coefficients] in
ipra_subst offsetDilation [subst_degreeWeights]

theorem offset_dilation_at (q F d U p a A i : PTm n)
    (hi : Γ ⊢[PRAAx] lt i (wordLength d U)) :
    Γ ⊢[PRAAx] entry (offsetDilation q F d U p a A) i ≐
      coeffScale q F (pw p (monus (quo i (wordBlock d U)) a)) (entry A i) := by
  refine (degree_weight_at _ _ _ _ _ _ _ _ hi).eqTrans ?_
  ipra_eval [pw,subst_coeffScale]

theorem offset_dilation_support (q F d U p a A : PTm n)
    (hA : Γ ⊢[PRAAx] jetSupport wordMask (pairT d U) q F (wordLength d U) A) :
    Γ ⊢[PRAAx] jetSupport wordMask (pairT d U) q F (wordLength d U)
      (offsetDilation q F d U p a A) :=
  degree_weights_support _ _ _ _ _ _ _ hA

theorem offset_dilation_vanish (q F d U p a A r : PTm n)
    (hA : Γ ⊢[PRAAx] jetVanish q F (wordLength d U) A r) :
    Γ ⊢[PRAAx] jetVanish q F (wordLength d U) (offsetDilation q F d U p a A) r := by
  unfold jetVanish
  ipra_enter [hi,low] with [hA] using [subst_wordLength,subst_jetVanish,subst_offsetDilation]
  refine (offset_dilation_at _ _ _ _ _ _ _ _ hi).eqTrans ?_
  exact (scalar_right_congr _ _ _ (jet_vanish_at _ _ _ _ _ _ hA hi low)).eqTrans
    (scalar_zero_vec _ _ _)

theorem offset_dilation_add (q F d U p a A B : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    let N := wordLength d U
    let D := offsetDilation q F d U p a
    Γ ⊢[PRAAx] D (jetAdd q F N A B) ≐ jetAdd q F N (D A) (D B) := by
  intro N D
  refine sequence_eq_of_entries _ _ _ _ _ ?_
  unfold N D
  ipra_enter [hi] with [hq] using [subst_wordLength,subst_offsetDilation,subst_jetAdd]
  refine (offset_dilation_at _ _ _ _ _ _ _ _ hi).eqTrans ?_
  refine (scalar_right_congr _ _ _ (jet_add_at _ _ _ _ _ _ hi)).eqTrans ?_
  refine (scalar_sum_vec _ _ _ _ _ hq).eqTrans (Prf.eqTrans ?_ (jet_add_at _ _ _ _ _ _ hi).eqSymm)
  exact sum_congr _ _ (offset_dilation_at _ _ _ _ _ _ _ _ hi).eqSymm
    (offset_dilation_at _ _ _ _ _ _ _ _ hi).eqSymm

#print axioms offset_dilation_at
#print axioms offset_dilation_support
#print axioms offset_dilation_vanish
#print axioms offset_dilation_add

end LeanProofs.IPRA.Algebra.FiniteSeries
