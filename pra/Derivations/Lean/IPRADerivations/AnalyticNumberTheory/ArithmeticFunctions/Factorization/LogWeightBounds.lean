import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Factorization.Valuation
import IPRADerivations.Core.OrderTactics
import IPRADerivations.Core.InductTactics
import IPRADerivations.Core.LogicTactics
import IPRADerivations.Core.RewriteTactics

/-! # Growth bounds for a pair of logarithmic denominators

Writing I = p² − 1, the second denominator p + 1 + ℓI
has a factor p + 1. Removing that factor leaves 1 + ℓ(p − 1).
Bounds for its product with p + rI will control both valuations. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000

namespace LeanProofs.IPRA.AnalyticNumberTheory.LogWeight

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem quadratic_growth (p a : PTm n) (h3 : Γ ⊢[PRAAx] le (succ two) p) :
    Γ ⊢[PRAAx] le (succ a * (a + succ two)) (pw p (succ a)) := by
  ipra_induct a using [pw]
  · exact le_congr (by ipra_ring) (Common.pw_one p).eqSymm h3
  · ipra_step [ih] with [h3] using [pw]
    ipra_scope b sh Δ shifting [p]
    refine le_trans ?_ (le_congr (.eqRefl _) (pw_succ p' (succ b)).eqSymm
      (Common.mul_le_mul ih h3))
    exact le_of_eq_add (d := two*b*b + (succ (succ (succ (succ two))))*b + one) (by ipra_ring)

theorem inner_lt (p r : PTm n) (hp : Γ ⊢[PRAAx] le two p) :
    Γ ⊢[PRAAx] lt (p + r * pred (pw p two)) (succ r * (p*p)) := by
  have h1 := le_trans Common.one_le_two hp
  have h := Common.pos_of_one_le (pw_one_le h1 two)
  have hsq : Γ ⊢[PRAAx] lt p (p*p) := by ipra_le! with [hp]
  have hI : Γ ⊢[PRAAx] le (pred (pw p two)) (p*p) :=
    le_congr (.eqRefl _) (h.eqSymm.eqTrans (Common.pw_two p)) (le_succ_self _)
  exact le_congr (succ_add _ _) (by ipra_ring)
    (Common.add_le_add hsq (mul_le_mul_left r hI))

theorem outer_le (p l : PTm n) (hp : Γ ⊢[PRAAx] le two p) (hl : Γ ⊢[PRAAx] le one l) :
    Γ ⊢[PRAAx] le (one + l * pred p) (l*p) := by
  have h := Common.pos_of_one_le (le_trans Common.one_le_two hp)
  refine le_trans (add_le_add_right _ hl) ?_
  exact le_congr (.eqRefl _) (((show Γ ⊢[PRAAx] l + l * pred p ≐ l * succ (pred p) by
    ipra_ring).eqTrans (congrMul (.eqRefl _) h.eqSymm))) (le_refl _)

theorem outer_lt (p l : PTm n) (hp : Γ ⊢[PRAAx] le two p) (hl : Γ ⊢[PRAAx] le one l) :
    Γ ⊢[PRAAx] lt (one + l * pred p) (pw p (succ l)) :=
  lt_of_le_of_lt (outer_le _ _ hp hl) (lt_congr (.eqRefl _) (pw_succ p l).eqSymm
    (Order.mul_lt_mul_right (le_trans Common.one_le_two hp) (Valuation.lt_pw hp l)))

theorem inner_lt_power (p r l : PTm n) (h3 : Γ ⊢[PRAAx] le (succ two) p)
    (hr : Γ ⊢[PRAAx] le r l) (hl : Γ ⊢[PRAAx] le two l) :
    Γ ⊢[PRAAx] lt (p + r * pred (pw p two)) (pw p (succ l)) := by
  let a := monus l two
  have e : Γ ⊢[PRAAx] l ≐ succ (succ a) := (eq_add_of_le hl).eqTrans (by ipra_ring)
  have g := quadratic_growth p a h3
  have small : Γ ⊢[PRAAx] le (succ r) (pw p (succ a)) := by
    refine le_trans (Common.succ_le_succ hr) (le_trans ?_ g)
    refine le_congr (congrSucc e.eqSymm) (.eqRefl _) ?_
    exact le_of_eq_add (d := a * (a + succ two)) (by ipra_ring)
  refine lt_of_lt_of_le (inner_lt p r (le_of_lt h3)) ?_
  refine le_congr (.eqRefl _) ?_ (mul_le_mul_right (p*p) small)
  ipra_rw [e,pw_succ p (succ (succ a)),pw_succ p (succ a)] using [pw]
  ipra_ring

private theorem product_lt (p r l b : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hl : Γ ⊢[PRAAx] le one l) (bound : Γ ⊢[PRAAx] le (succ r * l) (pw p b)) :
    Γ ⊢[PRAAx] lt ((p + r * pred (pw p two)) * (one + l * pred p))
      (pw p (succ (succ (succ b)))) := by
  have pos : Γ ⊢[PRAAx] le one (one + l * pred p) := le_add_right _ _
  refine lt_of_lt_of_le (Order.mul_lt_mul_right pos (inner_lt p r hp)) ?_
  refine le_trans (mul_le_mul_left _ (outer_le p l hp hl)) ?_
  refine le_congr (by ipra_ring) ?_ (mul_le_mul_right (p*p*p) bound)
  ipra_rw [pw_succ p (succ (succ b)),pw_succ p (succ b),pw_succ p b] using [pw]
  ipra_ring

theorem separated_lt (p r l : PTm n) (h3 : Γ ⊢[PRAAx] le (succ two) p)
    (hr : Γ ⊢[PRAAx] le (succ (succ (succ r))) l) :
    Γ ⊢[PRAAx] lt ((p + r * pred (pw p two)) * (one + l * pred p)) (pw p (succ l)) := by
  let a := r + monus l (succ (succ (succ r)))
  have e : Γ ⊢[PRAAx] l ≐ succ (succ (succ a)) := (eq_add_of_le hr).eqTrans (by unfold a; ipra_ring)
  have g := quadratic_growth p a h3
  have bound : Γ ⊢[PRAAx] le (succ r * l) (pw p (succ a)) := by
    refine le_trans ?_ g
    refine Common.mul_le_mul (Common.succ_le_succ (le_add_right _ _)) ?_
    exact le_congr (.eqRefl _) (e.eqTrans (by ipra_ring)) (le_refl _)
  exact lt_congr (.eqRefl _) (congrAp2 powF (congrSucc e.eqSymm) (.eqRefl _))
    (product_lt _ _ _ _ (le_of_lt h3) (le_trans (Common.one_le_succ _) hr) bound)

theorem adjacent_lt (p r l : PTm n) (h3 : Γ ⊢[PRAAx] le (succ two) p)
    (hl : Γ ⊢[PRAAx] le (succ two) l) (hr : Γ ⊢[PRAAx] succ r ≐ l) :
    Γ ⊢[PRAAx] lt ((p + r * pred (pw p two)) * (one + l * pred p)) (pw p (succ (succ l))) := by
  let a := monus l (succ two)
  have e : Γ ⊢[PRAAx] l ≐ succ (succ (succ a)) := (eq_add_of_le hl).eqTrans (by ipra_ring)
  have g := quadratic_growth p a h3
  have bound : Γ ⊢[PRAAx] le (succ r * l) (pw p (succ (succ a))) := by
    refine le_trans ?_ (le_congr (.eqRefl _) (pw_succ p (succ a)).eqSymm
      (Common.mul_le_mul g h3))
    refine le_congr (congrMul (hr.eqTrans e).eqSymm e.eqSymm) (.eqRefl _) ?_
    exact le_of_eq_add (d := two*a*(a+succ two)) (by ipra_ring)
  exact lt_congr (.eqRefl _) (congrAp2 powF (congrSucc (congrSucc e.eqSymm)) (.eqRefl _))
    (product_lt _ _ _ _ (le_of_lt h3) (le_trans (Common.one_le_succ _) hl) bound)

#print axioms inner_lt_power
#print axioms separated_lt
#print axioms adjacent_lt
#print axioms quadratic_growth
#print axioms inner_lt
#print axioms outer_le
#print axioms outer_lt

end LeanProofs.IPRA.AnalyticNumberTheory.LogWeight
