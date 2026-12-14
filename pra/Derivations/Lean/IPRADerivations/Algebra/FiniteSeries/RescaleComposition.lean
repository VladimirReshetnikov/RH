import IPRADerivations.Algebra.FiniteSeries.WordRescale
import IPRADerivations.Algebra.FiniteSeries.CoefficientPowers

/-! # Compose two rescalings of a packed series

The weight of each stored entry depends only on its degree. Composition
therefore multiplies the parameters even outside the word mask. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.SequenceComposition (sequence_eq_of_entries)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem word_rescale_comp (q F R S d L z w A : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    Γ ⊢[PRAAx] wordRescale q F R S d L z (wordRescale q F R S d L w A) ≐
      wordRescale q F R S d L (coeffMul q F R S w z) A := by
  refine sequence_eq_of_entries _ _ _ _ _ ?_
  ipra_enter [hi] with [hq,hF,hR] using [subst_wordRescale,subst_wordLength,subst_coeffMul,pw]
  refine (word_rescale_at _ _ _ _ _ _ _ _ _ hi).eqTrans
    (Prf.eqTrans ?_ (word_rescale_at _ _ _ _ _ _ _ _ _ hi).eqSymm)
  refine (mul_pair_congr _ _ _ _ (.eqRefl _) (word_rescale_at _ _ _ _ _ _ _ _ _ hi)).eqTrans ?_
  refine (coeff_mul_assoc _ _ _ _ _ _ _ hq hF hR).eqSymm.eqTrans (mul_pair_congr _ _ _ _ ?_ (.eqRefl _))
  exact (coeff_mul_comm _ _ _ _ _ _ (le_trans Common.one_le_two hq) hF).eqTrans
    (coeff_power_product _ _ _ _ _ _ _ hq hF hR).eqSymm

#print axioms word_rescale_comp

end LeanProofs.IPRA.Algebra.FiniteSeries
