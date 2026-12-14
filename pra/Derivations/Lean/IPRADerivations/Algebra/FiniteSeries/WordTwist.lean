import IPRADerivations.Algebra.FiniteSeries.RescaleProduct
import IPRADerivations.Algebra.FiniteSeries.ProductFactors
import IPRADerivations.Algebra.FiniteSeries.WordPowers

/-! # A multiplicative twist of a truncated series

The map A ↦ A(zX)^s respects the mask, multiplication and scalar
dilation. No condition on the order of z or the exponent s is needed. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def wordTwist (q F R S d L z s A : PTm n) :=
  jetPower q F R S (wordLength d L) (wordRescale q F R S d L z A) s
omit [Coefficients] in
ipra_subst wordTwist [subst_jetPower,subst_wordLength,subst_wordRescale]

theorem word_twist_congr (q F R S d L z s : PTm n) {A B : PTm n} (e : Γ ⊢[PRAAx] A ≐ B) :
    Γ ⊢[PRAAx] wordTwist q F R S d L z s A ≐ wordTwist q F R S d L z s B := by
  ipra_rw [e] using [subst_wordTwist]

theorem word_twist_support (q F R S d L z s A : PTm n)
    (hA : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) q F (wordLength d L) A) :
    Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) q F (wordLength d L)
      (wordTwist q F R S d L z s A) :=
  jet_support_power _ _ _ _ _ _ _ _ _ (word_mask_zero _ _) (word_support_closed _ _)
    (word_rescale_support _ _ _ _ _ _ _ _ hA)

theorem word_twist_mul (q F R S d L z s A B : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hA : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) q F (wordLength d L) A)
    (hB : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) q F (wordLength d L) B) :
    let N := wordLength d L
    let T := wordTwist q F R S d L z s
    Γ ⊢[PRAAx] T (jetMul q F R S N A B) ≐ jetMul q F R S N (T A) (T B) :=
  (jet_power_congr _ _ _ _ _ (word_rescale_mul _ _ _ _ _ _ _ _ _ hq hF hR hA hB)
    (.eqRefl _)).eqTrans (jet_power_mul _ _ _ _ _ _ _ _ hq hF hR)

theorem word_twist_dilation (q F R S d L z s p A : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hA : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) q F (wordLength d L) A) :
    let T := wordTwist q F R S d L z s
    Γ ⊢[PRAAx] T (wordDilation q F d L p A) ≐ wordDilation q F d L p (T A) :=
  (jet_power_congr _ _ _ _ _ (word_rescale_dilation _ _ _ _ _ _ _ _ _ (le_trans Common.one_le_two hq) hF)
    (.eqRefl _)).eqTrans (word_dilation_power _ _ _ _ _ _ _ _ _ hq hF hR
      (word_rescale_support _ _ _ _ _ _ _ _ hA)).eqSymm

#print axioms word_twist_congr
#print axioms word_twist_support
#print axioms word_twist_mul
#print axioms word_twist_dilation

end LeanProofs.IPRA.Algebra.FiniteSeries
