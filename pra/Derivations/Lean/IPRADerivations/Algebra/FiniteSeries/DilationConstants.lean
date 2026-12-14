import IPRADerivations.Algebra.FiniteSeries.ZeroSeries
import IPRADerivations.Algebra.FiniteSeries.OffsetPower

/-! # Zero and one under degree scaling -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.SequenceComposition (sequence_eq_of_entries)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem degree_weights_zero (f : PTm 2) (q F d U x : PTm n) :
    let Z := jetZero q F (wordLength d U)
    Γ ⊢[PRAAx] degreeWeights f q F d U Z x ≐ Z := by
  dsimp only
  refine sequence_eq_of_entries _ _ _ _ _ ?_
  ipra_enter [hi] using [subst_degreeWeights,subst_jetZero,subst_wordLength]
  refine (degree_weight_at _ _ _ _ _ _ _ _ hi).eqTrans ?_
  refine (scalar_right_congr _ _ _ (jet_zero_at _ _ _ _ hi)).eqTrans ?_
  exact (scalar_zero_vec _ _ _).eqTrans (jet_zero_at _ _ _ _ hi).eqSymm

theorem offset_dilation_zero (q F d U p a : PTm n) :
    let Z := jetZero q F (wordLength d U)
    Γ ⊢[PRAAx] offsetDilation q F d U p a Z ≐ Z :=
  degree_weights_zero _ _ _ _ _ _

theorem word_dilation_unit (q F R S d U p : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    let J := jetUnit q F R S (wordLength d U)
    Γ ⊢[PRAAx] wordDilation q F d U p J ≐ J := by
  refine Prf.eqTrans ?_ (offset_dilation_unit q F R S d U p zero hq hF hR)
  refine sequence_eq_of_entries _ _ _ _ _ ?_
  ipra_enter [hi] using [subst_wordDilation,subst_offsetDilation,subst_jetUnit,subst_wordLength]
  refine (word_dilation_at _ _ _ _ _ _ _ hi).eqTrans
    (Prf.eqTrans ?_ (offset_dilation_at _ _ _ _ _ _ _ _ hi).eqSymm)
  ipra_rw [monus_zero] using [subst_coeffScale,pw]

#print axioms degree_weights_zero
#print axioms offset_dilation_zero
#print axioms word_dilation_unit

end LeanProofs.IPRA.Algebra.FiniteSeries
