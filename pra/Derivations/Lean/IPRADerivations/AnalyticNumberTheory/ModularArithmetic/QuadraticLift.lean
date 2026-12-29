import IPRADerivations.Algebra.PowerDifference
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.QuadraticNewton
import IPRADerivations.Core.BinderTactics
import IPRADerivations.Core.InductTactics
import IPRADerivations.Core.Rec2Tactic

/-! # Lifting a negative square root along a progression

When p = 2dt + 1 each power of p has the same form, with a new
multiplier given by a geometric sum. A Newton step at p^(j+1) gives
a root modulo p^(2j+2). Keeping only the residue modulo p^(j+2)
bounds the recursive state and preserves all the previous digits. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 13000

namespace LeanProofs.IPRA.AnalyticNumberTheory.QuadraticNewton

open_ipra
open LeanProofs.IPRA.Algebra.PowerDifference (gd geom_sum)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p d t x j : PTm n}

theorem power_progression (k : PTm n) (a : Γ ⊢[PRAAx] p ≐ two*d*t+one) :
    Γ ⊢[PRAAx] pw p k ≐ two*d*(t*gd p one k)+one := by
  ipra_lc natEq (geom_sum (Γ := Γ) p k) + 𝔞 (gd p one k) * natEq a

private def advance (p d t j y : PTm n) :=
  rem (lift (pw p (succ j)) d (t*gd p one (succ j)) y) (pw p (succ (succ j)))

ipra_subst advance [subst_lift,gd,pw,rem,subst_ap2,subst_pairT]

private def evolve : PTm 3 :=
  let u := sndT (var 2)
  advance (fstT u) (fstT (sndT u)) (sndT (sndT u)) (var 0) (var 1)

def root (p d t x k : PTm n) :=
  ap2 (rec2 (fstT (var 0)) evolve) k (pairT x (pairT p (pairT d t)))

ipra_subst root [subst_ap2,subst_pairT]

private theorem root_zero (p d t x : PTm n) : Γ ⊢[PRAAx] root p d t x zero ≐ x := by
  ipra_rec2

private theorem root_succ (p d t x k : PTm n) :
    Γ ⊢[PRAAx] root p d t x (succ k) ≐ advance p d t k (root p d t x k) := by
  ipra_rec2 [evolve,subst_advance]

theorem root_compatible (p d t x k : PTm n) :
    Γ ⊢[PRAAx] rem (root p d t x (succ k)) (pw p (succ k)) ≐
      rem (root p d t x k) (pw p (succ k)) := by
  refine (rem_of_eq (root_succ p d t x k)).eqTrans ?_
  unfold advance lift
  exact (rem_rem_of_dvd (dvd_of_multiple (pw_succ p (succ k)))).eqTrans (Division.rem_add_mul _ _ _)

theorem root_residue (p d t x k : PTm n) :
    Γ ⊢[PRAAx] rem (root p d t x k) p ≐ rem x p := by
  ipra_induct k using [subst_root,rem]
  · exact rem_of_eq (root_zero p d t x)
  · ipra_step [ih] using [subst_root,rem]
    exact (rem_congr_of_dvd (Common.dvd_pw _ (Common.one_le_succ _))
      (root_compatible _ _ _ _ _)).eqTrans ih

private theorem advance_square (hp : Γ ⊢[PRAAx] le one p)
    (a : Γ ⊢[PRAAx] p ≐ two*d*t+one) (h : Γ ⊢[PRAAx] dvd (pw p (succ j)) (x*x+d)) :
    let y := advance p d t j x
    Γ ⊢[PRAAx] dvd (pw p (succ (succ j))) (y*y+d) := by
  let M := pw p (succ j)
  let z := lift M d (t*gd p one (succ j)) x
  have high := lifted_square (Common.pos_of_one_le (pw_one_le hp (succ j)))
    (power_progression (succ j) a) h
  have div := dvd_mul_pair (dvd_refl (Γ := Γ) M) (Common.dvd_pw p (Common.one_le_succ j))
  have low := dvd_trans_all (dvd_congr_left (pw_succ p (succ j)).eqSymm div) high
  have eq := rem_rem_of_dvd (x := z) (dvd_refl (Γ := Γ) (pw p (succ (succ j))))
  exact (Division.rem_add_congr_all (Division.rem_mul_congr_all eq eq) (.eqRefl _)).eqTrans low

theorem square_at_succ (k : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (a : Γ ⊢[PRAAx] p ≐ two*d*t+one) (h : Γ ⊢[PRAAx] dvd p (x*x+d)) :
    Γ ⊢[PRAAx] dvd (pw p (succ k)) (root p d t x k * root p d t x k + d) := by
  ipra_induct k using [subst_root,pw,dvd]
  · have eq := (root_zero (Γ := Γ) p d t x).eqSymm
    exact dvd_congr (congrAdd (congrMul eq eq) (.eqRefl _))
      (dvd_congr_left (Common.pw_one p).eqSymm h)
  · ipra_step [ih] with [hp,a] using [subst_root,pw,dvd]
    ipra_rw* [root_succ] using [dvd]
    exact advance_square hp a ih

theorem square_at_precision (k : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (a : Γ ⊢[PRAAx] p ≐ two*d*t+one) (h : Γ ⊢[PRAAx] dvd p (x*x+d)) :
    Γ ⊢[PRAAx] dvd (pw p k) (root p d t x k * root p d t x k + d) :=
  dvd_trans_all (dvd_of_multiple (pw_succ p k))
    (square_at_succ k (le_trans Common.one_le_two hp.andE₁) a h)

#print axioms power_progression
#print axioms subst_root
#print axioms root_compatible
#print axioms root_residue
#print axioms square_at_succ
#print axioms square_at_precision

end LeanProofs.IPRA.AnalyticNumberTheory.QuadraticNewton
