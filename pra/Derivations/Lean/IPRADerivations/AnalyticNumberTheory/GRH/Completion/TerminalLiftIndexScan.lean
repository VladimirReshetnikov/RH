import IPRADerivations.AnalyticNumberTheory.GRH.Completion.EffectiveIndexBound
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftMultipliers

/-! Charge the index at the actual harmonic weights. At most one
exceptional row contributes A. The other positive contributions
are bounded by B times the increments of the harmonic sum up to X.
The scan can continue past both supports. -/

set_option autoImplicit false
set_option maxHeartbeats 660000
set_option maxRecDepth 6400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftIndexScan

open_ipra exports
open Harmonic (S)
open HarmonicChebyshev (S_mono)
open EffectiveIndexScan (levelCount subst_levelCount levelCount_succ levelCount_le_one)

variable {n : ℕ} {Γ : List (Fm PTm n)} (w : ZB)

def row (N X U A B p x : PTm n) :=
  let l := inst2 w.pos p x
  let r := inst2 w.neg p x+A*eqb p N
  le (l+B*S (pred p) U) (r+B*S p U) ⋏ (le X p ⟶ le l r)

def rows (N X U A B j x : PTm n) :=
  let sh (t : PTm n) := Syn.shift t
  Fm.all (lt (var 0) (sh j) ⟶ row w (sh N) (sh X) (sh U) (sh A) (sh B) (var 0) (sh x))

def bound (N U A B j x k : PTm n) :=
  le (ap2 (sumF w.pos) j x) (ap2 (sumF w.neg) j x+A*levelCount N j+B*S k U)

ipra_subst row [S]
ipra_subst rows [Syn.shift_subst,Syn.subst_shift]
ipra_subst bound [S]

private theorem step (N X U A B p x : PTm n)
    (ih : Γ ⊢[PRAAx] bound w N U A B p x (pred p) ⋏ bound w N U A B p x X)
    (h : Γ ⊢[PRAAx] row w N X U A B p x) :
    Γ ⊢[PRAAx] bound w N U A B (succ p) x (pred (succ p)) ⋏ bound w N U A B (succ p) x X := by
  dsimp only [row] at h
  dsimp only [bound] at ih ⊢
  ipra_rw [sum_succ w.pos p x,sum_succ w.neg p x,levelCount_succ N p,pred_succ p] using [S]
  have first : Γ ⊢[PRAAx] le (ap2 (sumF w.pos) p x + inst2 w.pos p x)
      (ap2 (sumF w.neg) p x + inst2 w.neg p x + A*(levelCount N p+eqb p N)+B*S p U) := by
    ipra_le sl ih.andE₁ + sl h.andE₁
  refine .andI first ?_
  ipra_rcases lt_or_le p X as low | high with *
  · exact le_trans first (add_le_add_left _ (mul_le_mul_left B (S_mono U (le_of_lt low))))
  · have tail := h.andE₂.impE high
    unfold inst2 at tail
    ipra_le sl ih.andE₂ + sl tail

theorem scan (N X U A B j x : PTm n) (h : Γ ⊢[PRAAx] rows w N X U A B j x) :
    Γ ⊢[PRAAx] bound w N U A B j x (pred j) ⋏ bound w N U A B j x X := by
  ipra_induct_upto j (by exact ⟨le_QF _ _,le_QF _ _⟩) using [subst_bound]
  · dsimp only [bound]
    ipra_rw [sum_zero w.pos x]
    exact .andI (zero_le _) (zero_le _)
  · ipra_step [ih,hp] with [h] using [subst_bound,subst_rows]
    ipra_specialize h at (var 0) as point with [hp] using [rows]
    exact step w _ _ _ _ _ _ _ ih point

theorem total (N X U A B j x : PTm n) (h : Γ ⊢[PRAAx] rows w N X U A B j x) :
    Γ ⊢[PRAAx] zle (w.sum j x) (ZT.ofNat (A+B*S X U)) := by
  have last := (scan w N X U A B j x h).andE₂
  unfold bound at last
  dsimp only [zle, ZB.sum, ZT.ofNat]
  ipra_le sl last + 𝔞 A*sl (levelCount_le_one N j)

#print axioms scan
#print axioms total

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftIndexScan
