import IPRADerivations.Core.Division
import IPRADerivations.Foundations.SumLabelFold

/-! # Periodicity of additive labels

When the period has the label of zero, every natural multiple does too.
Removing the quotient term in Euclidean division then preserves the label. -/

set_option autoImplicit false
set_option maxHeartbeats 750000

namespace LeanProofs.IPRA.Foundations.SumLabelFold

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)} (L : PTm 2) (op : PTm 3)
variable {a b c d m : PTm n}

theorem map_add_congr (w : PTm n) (law : Γ ⊢[PRAAx] preservesAdd L op w)
    (h : Γ ⊢[PRAAx] inst2 L a w ≐ inst2 L b w)
    (h' : Γ ⊢[PRAAx] inst2 L c w ≐ inst2 L d w) :
    Γ ⊢[PRAAx] inst2 L (a+c) w ≐ inst2 L (b+d) w :=
  (map_add L op w a c law).eqTrans
    ((congrInst3 op h h' (.eqRefl w)).eqTrans (map_add L op w b d law).eqSymm)

theorem map_add_left (w c : PTm n) (law : Γ ⊢[PRAAx] preservesAdd L op w)
    (h : Γ ⊢[PRAAx] inst2 L a w ≐ inst2 L b w) :
    Γ ⊢[PRAAx] inst2 L (c+a) w ≐ inst2 L (c+b) w :=
  map_add_congr L op w law (.eqRefl (inst2 L c w)) h

theorem map_multiple (w k : PTm n) (law : Γ ⊢[PRAAx] preservesAdd L op w)
    (period : Γ ⊢[PRAAx] inst2 L m w ≐ inst2 L zero w) :
    Γ ⊢[PRAAx] inst2 L (m*k) w ≐ inst2 L zero w := by
  ipra_induct k using [subst_inst2]
  · exact congrInst2 L (mul_zero m) (.eqRefl w)
  · ipra_step [ih] with [law,period] using [subst_preservesAdd,subst_inst2]
    refine (congrInst2 L (mul_succ _ _) (.eqRefl _)).eqTrans ?_
    exact (map_add_congr L op _ law ih period).eqTrans
      (congrInst2 L (zero_add zero) (.eqRefl _))

theorem map_rem (w a : PTm n) (law : Γ ⊢[PRAAx] preservesAdd L op w)
    (period : Γ ⊢[PRAAx] inst2 L m w ≐ inst2 L zero w) :
    Γ ⊢[PRAAx] inst2 L a w ≐ inst2 L (rem a m) w := by
  refine (congrInst2 L (div_mod_eq a m) (.eqRefl w)).eqTrans ?_
  exact (map_add_congr L op w law (map_multiple L op w (quo a m) law period)
    (.eqRefl (inst2 L (rem a m) w))).eqTrans (congrInst2 L (zero_add _) (.eqRefl w))

#print axioms map_add_congr
#print axioms map_add_left
#print axioms map_multiple
#print axioms map_rem

end LeanProofs.IPRA.Foundations.SumLabelFold
