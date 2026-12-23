import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCollisionZero
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.OppositePowerExclusion

/-! # Vanishing collisions at the ramified prime

The ordinary candidate has residue 9239 modulo 18480, hence seven
modulo sixteen. Every recorded power misses the residue required
for a collision. The conclusion holds for any choice of marks.
The separate charge for the exponent zero is unchanged. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 9000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.PrimeStage

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries (positiveGaps)
open LeanProofs.IPRA.OrderTactics (one_le_of_mul_left)

variable {n : ℕ} {Γ : List (Fm PTm n)} (a : PrimeStage n)

theorem collision_zero_of_seven (ok : Γ ⊢[PRAAx] a.valid) (hd : Γ ⊢[PRAAx] dvd a.q a.D)
    (h16 : Γ ⊢[PRAAx] dvd (num 16) a.q) (h7 : Γ ⊢[PRAAx] rem a.p (num 16) ≐ num 7) :
    Γ ⊢[PRAAx] a.collisions ≐ zero := by
  unfold valid at ok
  ipra_rcases ok as ⟨hp,nd,hD,hx,hN,hb,div,_⟩
  have hq := one_le_of_mul_left (le_congr (.eqRefl _) (factor_of_dvd hd) hD)
  refine collision_of_no_hit a.branch.step a.p a.q a.D a.places a.x a.N a.b a.marks
    (positiveGaps a.branch.step (succ a.t)) (succ a.t) hq hD hd hx hN hb div (gcd_prime hp nd) ?_
  ipra_enter [_hi,_small] with [h16,h7] using [dvd,rem,subst_ap2,PTm.subst_num]
  exact OddPowerPeriod.no_hit_of_seven _ _ _ h16 h7

theorem ramified_collision_zero (ok : Γ ⊢[PRAAx] a.valid) (branch : a.branch = .ramified)
    (h16 : Γ ⊢[PRAAx] dvd (num 16) a.q) (d7 : Γ ⊢[PRAAx] rem a.d (num 16) ≐ num 7) :
    Γ ⊢[PRAAx] a.collisions ≐ zero := by
  have guards := ok
  unfold valid at guards
  ipra_rcases guards as ⟨_,_,_,_,_,_,_,_,_,_,_,side⟩
  simp only [branchCondition,branch] at side
  exact a.collision_zero_of_seven ok side.andE₂.andE₂.andE₁ h16 ((rem_of_eq side.andE₁).eqTrans d7)

theorem ramified_covered (L V : PTm n) (ok : Γ ⊢[PRAAx] a.valid) (branch : a.branch = .ramified)
    (h16 : Γ ⊢[PRAAx] dvd (num 16) a.q) (d7 : Γ ⊢[PRAAx] rem a.d (num 16) ≐ num 7) :
    Γ ⊢[PRAAx] a.earlyCovered L V :=
  a.covered_of_collision_zero L V ok (a.ramified_collision_zero ok branch h16 d7)

/-- The candidate's progression equality supplies the stronger residue
needed here. Its residue modulo eight alone would be insufficient. -/
theorem ramified_progression {p : PTm n} (res : Γ ⊢[PRAAx] rem p (num 18480) ≐ num 9239) :
    Γ ⊢[PRAAx] dvd (num 16) (num 18480) ⋏ rem p (num 16) ≐ num 7 := by
  have div : Γ ⊢[PRAAx] dvd (num 16) (num 18480) :=
    dvd_of_multiple (k := num 1155) (by ipra_ring)
  have split : Γ ⊢[PRAAx] num 9239 ≐ num 16*num 577+num 7 := by ipra_ring
  have small := (div_mod_unique_at (Common.pos_of_one_le (by ipra_le!)) split (by ipra_le!)).andE₂
  exact .andI div ((rem_rem_of_dvd div).eqSymm.eqTrans ((rem_of_eq res).eqTrans small))

theorem ordinary_ramified_zero (ok : Γ ⊢[PRAAx] a.valid) (branch : a.branch = .ramified)
    (hq : Γ ⊢[PRAAx] dvd (num 18480) a.q)
    (res : Γ ⊢[PRAAx] rem a.d (num 18480) ≐ num 9239) :
    Γ ⊢[PRAAx] a.collisions ≐ zero := by
  ipra_rcases ramified_progression res as ⟨div,h7⟩
  exact a.ramified_collision_zero ok branch (dvd_trans_all div hq) h7

theorem ordinary_ramified_covered (L V : PTm n) (ok : Γ ⊢[PRAAx] a.valid)
    (branch : a.branch = .ramified) (hq : Γ ⊢[PRAAx] dvd (num 18480) a.q)
    (res : Γ ⊢[PRAAx] rem a.d (num 18480) ≐ num 9239) :
    Γ ⊢[PRAAx] a.earlyCovered L V :=
  a.covered_of_collision_zero L V ok (a.ordinary_ramified_zero ok branch hq res)

#print axioms collision_zero_of_seven
#print axioms ramified_collision_zero
#print axioms ramified_covered
#print axioms ramified_progression
#print axioms ordinary_ramified_zero
#print axioms ordinary_ramified_covered

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.PrimeStage
