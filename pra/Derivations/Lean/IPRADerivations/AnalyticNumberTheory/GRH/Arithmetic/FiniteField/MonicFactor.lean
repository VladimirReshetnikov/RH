import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.FiniteField.MonicCode

/-! Multiply a monic of degree k by X+a. Each output digit
is a sum involving two consecutive entries in the old list.
The last digit uses zero beyond the old degree. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField.Monic

open_ipra exports
open LeanProofs.IPRA.Foundations.ConstantRadixPacking (packed subst_packed packed_lt packed_digit)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def combine (p d H a b c : PTm n) := plus p d b (mul p d H a c)

def factorBody : PTm 2 :=
  let z := fstT (var 1)
  let w := sndT (var 1)
  let p := fstT z
  let d := fstT (sndT z)
  combine p d (fstT (sndT (sndT z))) (sndT (sndT (sndT z)))
    (lower p d w (var 0)) (slot p d w (var 0))

def adjoin (p d H a k w : PTm n) :=
  packed factorBody (succ k) (pairT (args p d H a) w) (pw p d)

ipra_subst combine [subst_mul,subst_plus]
ipra_subst adjoin [subst_packed]

theorem body_at (p d H a w i : PTm n) :
    Γ ⊢[PRAAx] inst2 factorBody i (pairT (args p d H a) w) ≐
      combine p d H a (lower p d w i) (slot p d w i) := by
  unfold args
  ipra_eval [factorBody,subst_combine,subst_lower,subst_slot]

variable {p d H k i : PTm n}

theorem body_bound (h : Γ ⊢[PRAAx] valid p d H) (a w N : PTm n) :
    Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      lt (inst2 factorBody (var 0) (Syn.shift (pairT (args p d H a) w))) (Syn.shift (pw p d))) := by
  ipra_enter [hi] with [h] using [subst_args,subst_valid]
  exact lt_congr (body_at _ _ _ _ _ _).eqSymm (.eqRefl _)
    (plus_lt h (lower_lt h _ _) (bound h _ _))

theorem adjoin_small (h : Γ ⊢[PRAAx] valid p d H) (a k w : PTm n) :
    Γ ⊢[PRAAx] small p d (succ k) (adjoin p d H a k w) :=
  packed_lt _ _ _ _ (body_bound h a w _)

theorem adjoin_at (h : Γ ⊢[PRAAx] valid p d H) (a w : PTm n) (hi : Γ ⊢[PRAAx] lt i (succ k)) :
    Γ ⊢[PRAAx] lower p d (adjoin p d H a k w) i ≐ combine p d H a (lower p d w i) (slot p d w i) :=
  (packed_digit _ _ _ _ _ (body_bound h a w _) hi).eqTrans (body_at _ _ _ _ _ _)

#print axioms body_at
#print axioms adjoin_small
#print axioms adjoin_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField.Monic
