import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.SignedLabelKernel
import IPRADerivations.Foundations.PeriodicSumLabel

/-! # Cancellation in a periodic image

For a positive period m, translating a comparison by (m−1)a
cancels a. This only uses addition on the image, so no inverse
operation on the ambient labels has to be represented. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic

open_ipra
open LeanProofs.IPRA.Foundations.SumLabelFold

variable {n : ℕ} {Γ : List (Fm PTm n)} (L : PTm 2) (op : PTm 3)
variable {m w : PTm n}

theorem cancel_offset (a x : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (law : Γ ⊢[PRAAx] preservesAdd L op w)
    (period : Γ ⊢[PRAAx] inst2 L m w ≐ inst2 L zero w)
    (hit : Γ ⊢[PRAAx] inst2 L (a+x) w ≐ inst2 L a w) :
    Γ ⊢[PRAAx] inst2 L x w ≐ inst2 L zero w := by
  have eq : Γ ⊢[PRAAx] pred m*a+a ≐ m*a :=
    (succ_mul (pred m) a).eqSymm.eqTrans (congrMul (Common.pos_of_one_le hm).eqSymm (.eqRefl a))
  have zeroLabel := (congrInst2 L eq (.eqRefl w)).eqTrans (map_multiple L op w a law period)
  refine (congrInst2 L (zero_add x).eqSymm (.eqRefl w)).eqTrans ?_
  refine (map_add_congr L op w law zeroLabel.eqSymm (.eqRefl (inst2 L x w))).eqTrans ?_
  exact (congrInst2 L (add_assoc _ _ _) (.eqRefl w)).eqTrans
    ((map_add_left L op w (pred m*a) law hit).eqTrans zeroLabel)

private theorem translated (a x : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (law : Γ ⊢[PRAAx] preservesAdd L op w)
    (period : Γ ⊢[PRAAx] inst2 L m w ≐ inst2 L zero w) :
    Γ ⊢[PRAAx] Fm.iff (labelAt L m w (a+x) ≐ labelAt L m w a) (kernelAt L m w x) := by
  have norm := fun t => map_rem L op w t law period
  refine .iffI (.impI ?_) (.impI ?_)
  · have hit := ((norm (a+x)).wk.eqTrans (.hyp0 : _ ⊢[PRAAx] labelAt L m w (a+x) ≐ labelAt L m w a)).eqTrans
      (norm a).eqSymm.wk
    exact (norm x).eqSymm.wk.eqTrans (cancel_offset L op a x hm.wk law.wk period.wk hit)
  · have hit := (norm x).wk.eqTrans (.hyp0 : _ ⊢[PRAAx] kernelAt L m w x)
    refine (norm (a+x)).eqSymm.wk.eqTrans ((map_add_left L op w a law.wk hit).eqTrans ?_)
    exact (congrInst2 L (add_zero a) (.eqRefl w)).eqTrans (norm a).wk

theorem periodic_translation (x : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (law : Γ ⊢[PRAAx] preservesAdd L op w)
    (period : Γ ⊢[PRAAx] inst2 L m w ≐ inst2 L zero w) :
    Γ ⊢[PRAAx] translationAt L m w x := by
  unfold translationAt
  ipra_enter with [hm,law,period] using [subst_preservesAdd,subst_inst2]
  exact translated L op _ _ hm law period

#print axioms cancel_offset
#print axioms periodic_translation

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic
