import IPRADerivations.Algebra.FiniteSeries.WordRescale
import IPRADerivations.Algebra.FiniteSeries.Indeterminate

/-! # Rescaling a normalized series by the unit

Each weight is one, so rescaling agrees with multiplication by
the constant unit series. Normalization recovers the original code. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.SequenceComposition (sequence_eq_of_entries)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem word_rescale_normalize (q F R S d L A : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    Γ ⊢[PRAAx] wordRescale q F R S d L (coeffUnit q F R S) A ≐
      jetMul q F R S (wordLength d L) (jetUnit q F R S (wordLength d L)) A := by
  have pos := le_trans Common.one_le_two hq
  refine Prf.eqTrans ?_ (jet_const_mul _ _ _ _ _ _ _ pos).eqSymm
  refine sequence_eq_of_entries _ _ _ _ _ ?_
  ipra_enter [hi] with [hq,hF,hR] using [subst_wordRescale,subst_jetAct,subst_wordLength,subst_coeffUnit,pw]
  refine (word_rescale_at _ _ _ _ _ _ _ _ _ hi).eqTrans (Prf.eqTrans ?_ (jet_act_at _ _ _ _ _ _ _ _ hi).eqSymm)
  exact mul_pair_congr _ _ _ _ (coeff_unit_power _ _ _ _ _ hq hF hR) (.eqRefl _)

theorem word_rescale_identity (q F R S d L A : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (fixed : Γ ⊢[PRAAx] jetMul q F R S (wordLength d L) A (jetUnit q F R S (wordLength d L)) ≐ A) :
    Γ ⊢[PRAAx] wordRescale q F R S d L (coeffUnit q F R S) A ≐ A := by
  refine (word_rescale_normalize _ _ _ _ _ _ _ hq hF hR).eqTrans ?_
  exact (jet_mul_comm _ _ _ _ _ _ _ (le_trans Common.one_le_two hq) hF).eqTrans fixed

#print axioms word_rescale_normalize
#print axioms word_rescale_identity

end LeanProofs.IPRA.Algebra.FiniteSeries
