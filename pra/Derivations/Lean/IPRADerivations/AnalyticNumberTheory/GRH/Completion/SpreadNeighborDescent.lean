import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTest

/-! Descent of the two-coordinate tests from p² to p. When all
coefficients of v are divisible by p, testing p times a coordinate
also forces that divisibility for w. One can then divide the two
rows and test them over the residue field. -/

set_option autoImplicit false
set_option maxHeartbeats 420000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborDescent

open_ipra
open SpreadNeighborPivot (silent)
open SpreadNeighborTest (detects)
open SpreadNeighborTag (divide divide_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem scale {p : PTm n} (a : PTm n) (hp : Γ ⊢[PRAAx] le two p) :
    Γ ⊢[PRAAx] rem (p*a) (p*p) ≐ p*rem a p := by
  have pos := Common.pos_of_two_le hp
  have split := div_mod_unique_at (x := p*a) (q := a) (r := zero) pos (add_zero _).eqSymm
    (le_trans Common.one_le_two hp)
  refine (Division.div_mod_mul pos pos).andE₂.eqTrans ?_
  ipra_rw [split.andE₁,split.andE₂,add_zero]

theorem multiple {p a : PTm n} (hp : Γ ⊢[PRAAx] le two p)
    (ha : Γ ⊢[PRAAx] rem a p ≐ zero) : Γ ⊢[PRAAx] rem (p*a) (p*p) ≐ zero :=
  (scale a hp).eqTrans ((congrMul (.eqRefl _) ha).eqTrans (mul_zero _))

theorem forced (v w : PTm 2) (p i x y t : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (h : Γ ⊢[PRAAx] detects v w p i x y)
    (ht : Γ ⊢[PRAAx] lt t (succ i)) (ha : Γ ⊢[PRAAx] rem (inst2 v t x) p ≐ zero) :
    Γ ⊢[PRAAx] rem (inst2 w t y) p ≐ zero := by
  have e := SpreadNeighborTest.compare v w _ _ _ _ p t zero t hp h ht ht
    ((multiple hp ha).eqTrans ((congrAp2 remF (zero_mul _) (.eqRefl _)).eqTrans (rem_zero _)).eqSymm)
  ipra_rw [zero_mul,rem_zero,scale _ hp] at e
  exact Common.mul_cancel_eq (Common.pos_of_two_le hp) (e.eqTrans (mul_zero p).eqSymm)

theorem scaled (v : PTm 2) (p x a t : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (ha : Γ ⊢[PRAAx] rem (inst2 v t x) p ≐ zero) :
    Γ ⊢[PRAAx] rem (a*inst2 v t x) (p*p) ≐
      p*rem (a*inst2 (divide v) t (pairT p x)) p := by
  ipra_rw [divide_at]
  refine .eqTrans ?_ (scale _ hp)
  apply congrAp2 remF _ (.eqRefl _)
  refine (congrMul (.eqRefl a) (div_mod_at (Common.pos_of_two_le hp)).andE₁).eqTrans ?_
  ipra_rw [ha]
  ipra_ring

theorem at_index (v : PTm 2) (p i x t : PTm n) (h : Γ ⊢[PRAAx] silent v p i x)
    (ht : Γ ⊢[PRAAx] lt t (succ i)) :
    Γ ⊢[PRAAx] rem (inst2 v t x) p ≐ zero := by
  ipra_elim h at t with [ht] using [silent]

theorem descend (v w : PTm 2) (p i x y a t b j : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (h : Γ ⊢[PRAAx] detects v w p i x y)
    (all : Γ ⊢[PRAAx] silent v p i x)
    (ht : Γ ⊢[PRAAx] lt t (succ i)) (hj : Γ ⊢[PRAAx] lt j (succ i))
    (e : Γ ⊢[PRAAx] rem (a*inst2 (divide v) t (pairT p x)) p ≐
      rem (b*inst2 (divide v) j (pairT p x)) p) :
    Γ ⊢[PRAAx] rem (a*inst2 (divide w) t (pairT p y)) p ≐
      rem (b*inst2 (divide w) j (pairT p y)) p := by
  have m := at_index v _ _ _ _ all ht
  have n := at_index v _ _ _ _ all hj
  have mt := forced v w _ _ _ _ _ hp h ht m
  have nj := forced v w _ _ _ _ _ hp h hj n
  have r := SpreadNeighborTest.compare v w _ _ _ _ a t b j hp h ht hj
    ((scaled v _ _ _ _ hp m).eqTrans ((congrMul (.eqRefl _) e).eqTrans (scaled v _ _ _ _ hp n).eqSymm))
  exact Common.mul_cancel_eq (Common.pos_of_two_le hp)
    ((scaled w _ _ _ _ hp mt).eqSymm.eqTrans (r.eqTrans (scaled w _ _ _ _ hp nj)))

#print axioms descend

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborDescent
