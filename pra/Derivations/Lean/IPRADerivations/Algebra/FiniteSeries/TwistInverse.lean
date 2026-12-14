import IPRADerivations.Algebra.FiniteSeries.WordTwist
import IPRADerivations.Algebra.FiniteSeries.CommonPower

/-! # A multiplicative twist fixes the normalized inverse of a fixed jet -/

set_option autoImplicit false
set_option maxHeartbeats 1250000

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem word_twist_unit (q F R S d L z s : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    let U := jetUnit q F R S (wordLength d L)
    Γ ⊢[PRAAx] wordTwist q F R S d L z s U ≐ U :=
  (jet_power_congr _ _ _ _ _ (word_rescale_unit _ _ _ _ _ _ _ hq hF hR) (.eqRefl _)).eqTrans
    (jet_unit_power _ _ _ _ _ _ hq hF hR)

theorem twist_fixed_inverse (q F R S d L z s A B : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hA : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) q F (wordLength d L) A)
    (hB : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) q F (wordLength d L) B)
    (fixed : Γ ⊢[PRAAx] jetMul q F R S (wordLength d L) B (jetUnit q F R S (wordLength d L)) ≐ B)
    (inv : Γ ⊢[PRAAx] wordTwist q F R S d L z s A ≐ A)
    (cancel : Γ ⊢[PRAAx] jetMul q F R S (wordLength d L) B A ≐ jetUnit q F R S (wordLength d L)) :
    Γ ⊢[PRAAx] wordTwist q F R S d L z s B ≐ B := by
  let N := wordLength d L
  let T := wordTwist q F R S d L z s
  have other : Γ ⊢[PRAAx] jetMul q F R S N A (T B) ≐ jetUnit q F R S N := by
    refine (jet_mul_comm _ _ _ _ _ _ _ (le_trans Common.one_le_two hq) hF).eqTrans ?_
    refine (jet_mul_congr _ _ _ _ _ (.eqRefl _) inv.eqSymm).eqTrans ?_
    refine (word_twist_mul _ _ _ _ _ _ _ _ _ _ hq hF hR hB hA).eqSymm.eqTrans ?_
    exact (word_twist_congr _ _ _ _ _ _ _ _ cancel).eqTrans (word_twist_unit _ _ _ _ _ _ _ _ hq hF hR)
  refine (jet_power_unit _ _ _ _ _ _ _ hq hF hR).eqSymm.eqTrans ?_
  refine (jet_mul_congr _ _ _ _ _ cancel.eqSymm (.eqRefl _)).eqTrans ?_
  refine (jet_mul_assoc _ _ _ _ _ _ _ _ hq hF hR).eqTrans ?_
  exact (jet_mul_congr _ _ _ _ _ (.eqRefl _) other).eqTrans fixed

#print axioms word_twist_unit
#print axioms twist_fixed_inverse

end LeanProofs.IPRA.Algebra.FiniteSeries
