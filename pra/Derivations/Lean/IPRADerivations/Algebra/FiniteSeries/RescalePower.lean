import IPRADerivations.Algebra.FiniteSeries.RescaleProduct
import IPRADerivations.Algebra.FiniteSeries.WordPowers

/-! # Rescaling a packed series commutes with taking a power

The degree weights act multiplicatively on supported tables, including
the zeroth power. Neither a unit assumption on the table nor an order
assumption on the rescaling coefficient is needed. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem word_rescale_congr (q F R S d L : PTm n) {z w A B : PTm n}
    (ez : Γ ⊢[PRAAx] z ≐ w) (e : Γ ⊢[PRAAx] A ≐ B) :
    Γ ⊢[PRAAx] wordRescale q F R S d L z A ≐ wordRescale q F R S d L w B := by
  ipra_rw [ez,e] using [subst_wordRescale]

theorem word_rescale_power (q F R S d L z A m : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hA : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) q F (wordLength d L) A) :
    let N := wordLength d L
    Γ ⊢[PRAAx] wordRescale q F R S d L z (jetPower q F R S N A m) ≐
      jetPower q F R S N (wordRescale q F R S d L z A) m := by
  dsimp only
  ipra_induct m using [subst_wordRescale,subst_wordLength,subst_jetPower]
  · refine (word_rescale_congr _ _ _ _ _ _ (.eqRefl _) (jet_power_zero _ _ _ _ _ _)).eqTrans ?_
    exact (word_rescale_unit _ _ _ _ _ _ _ hq hF hR).eqTrans (jet_power_zero _ _ _ _ _ _).eqSymm
  · ipra_step [ih] with [hq,hF,hR,hA] using [subst_wordRescale,subst_wordLength,
      subst_jetSupport,subst_jetPower,pw]
    refine (word_rescale_congr _ _ _ _ _ _ (.eqRefl _) (jet_power_succ _ _ _ _ _ _ _)).eqTrans ?_
    refine (word_rescale_mul _ _ _ _ _ _ _ _ _ hq hF hR ?_ hA).eqTrans
      ((jet_mul_congr _ _ _ _ _ ih (.eqRefl _)).eqTrans (jet_power_succ _ _ _ _ _ _ _).eqSymm)
    exact jet_support_power _ _ _ _ _ _ _ _ _ (word_mask_zero _ _) (word_support_closed _ _) hA

#print axioms word_rescale_congr
#print axioms word_rescale_power

end LeanProofs.IPRA.Algebra.FiniteSeries
