import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNewtonSelect

/-! Iterate the least-slope choice. Each step from an unfinished
path strictly advances, so the degree is an unconditional stopping
time for a monic polynomial with nonzero constant term. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNewtonPath

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open RationalArgmin (rationalLE)
open RationalPrimeValuation (nonzero subst_nonzero)
open TerminalNewtonSelect (advance secant progress stopped minimal subst_advance)
open TerminalNewtonSum (path)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def pack (P p m : PTm n) := pairT P (pairT p m)

def step : PTm 3 :=
  let y := sndT (var 2)
  advance (fstT (var 2)) (fstT y) (sndT y) (var 1)

def walk (P p m i : PTm n) := ap2 (rec2 zero step) i (pack P p m)

ipra_subst pack
ipra_subst walk [subst_pack]

theorem start (P p m : PTm n) : Γ ⊢[PRAAx] walk P p m zero ≐ zero :=
  by simpa only [walk,PTm.subst_zero] using rec2_zero (Γ := Γ) zero step (pack P p m)

theorem update (P p m i : PTm n) :
    Γ ⊢[PRAAx] walk P p m (succ i) ≐ advance P p m (walk P p m i) := by
  refine (rec2_succ (Γ := Γ) zero step i (pack P p m)).eqTrans ?_
  change Γ ⊢[PRAAx] inst3 step i (walk P p m i) (pack P p m) ≐ _
  ipra_eval [step,pack]

private theorem move (P p m i j : PTm n) (hi : Γ ⊢[PRAAx] lt i m)
    (hm : Γ ⊢[PRAAx] nonzero (entry P m)) (h : Γ ⊢[PRAAx] le i j) :
    Γ ⊢[PRAAx] le (succ i) (advance P p m j) ⋏ le (advance P p m j) m ⋏
      nonzero (entry P (advance P p m j)) := by
  ipra_cases (lt_or_le j m) as [early,late] with [hi,hm,h]
  · have a := progress P p m j hm early
    exact .andI (le_trans (Order.succ_le_succ h) a.andE₁) a.andE₂
  · ipra_rw [stopped P p m j late] using [subst_nonzero,subst_entry]
    exact .andI hi (.andI (le_refl _) hm)

theorem invariant (P p m i : PTm n) (hi : Γ ⊢[PRAAx] le i m)
    (h0 : Γ ⊢[PRAAx] nonzero (entry P zero)) (hm : Γ ⊢[PRAAx] nonzero (entry P m)) :
    Γ ⊢[PRAAx] le i (walk P p m i) ⋏ le (walk P p m i) m ⋏
      nonzero (entry P (walk P p m i)) := by
  ipra_induct_upto i (by exact ⟨trivial,trivial,trivial⟩) using [subst_walk,subst_nonzero,subst_entry]
  · ipra_rw [start P p m] using [subst_nonzero,subst_entry]
    exact .andI (le_refl _) (.andI (zero_le _) h0)
  · ipra_step [ih,hj] with [hi,hm] using [subst_walk,subst_nonzero,subst_entry]
    ipra_scope j sh Δ shifting [P,p,m]
    change Δ ⊢[PRAAx] le (succ j) (walk P' p' m' (succ j)) ⋏
      le (walk P' p' m' (succ j)) m' ⋏ nonzero (entry P' (walk P' p' m' (succ j)))
    ipra_rw [update P' p' m' j] using [subst_nonzero,subst_entry]
    exact move P' p' m' j (walk P' p' m' j) (le_trans hj hi) hm ih.andE₁

theorem finish (P p m : PTm n)
    (h0 : Γ ⊢[PRAAx] nonzero (entry P zero)) (hm : Γ ⊢[PRAAx] nonzero (entry P m)) :
    Γ ⊢[PRAAx] walk P p m m ≐ m := by
  have a := invariant P p m m (le_refl _) h0 hm
  exact le_antisymm a.andE₂.andE₁ a.andE₁

theorem ordered (P p m i : PTm n) (hi : Γ ⊢[PRAAx] lt i m)
    (h0 : Γ ⊢[PRAAx] nonzero (entry P zero)) (hm : Γ ⊢[PRAAx] nonzero (entry P m)) :
    Γ ⊢[PRAAx] le (walk P p m i) (walk P p m (succ i)) ⋏ le (walk P p m (succ i)) m := by
  have prior := (invariant P p m i (le_of_lt hi) h0 hm).andE₂.andE₁
  ipra_rw [update P p m i]
  ipra_cases (lt_or_le (walk P p m i) m) as [early,late] with [prior,hm]
  · have a := progress P p m _ hm early
    exact .andI (le_of_lt a.andE₁) a.andE₂.andE₁
  · ipra_rw [stopped P p m _ late]
    exact .andI prior (le_refl _)

theorem supporting (P p m i j : PTm n)
    (hj : Γ ⊢[PRAAx] le j m) (h : Γ ⊢[PRAAx] lt (walk P p m i) j)
    (nz : Γ ⊢[PRAAx] nonzero (entry P j)) :
    Γ ⊢[PRAAx] rationalLE (secant P p (walk P p m i) (walk P p m (succ i)))
      (secant P p (walk P p m i) j) := by
  ipra_rw [update P p m i] using [RationalArgmin.subst_rationalLE,TerminalNewtonSelect.subst_secant]
  exact minimal _ _ _ _ _ hj h nz

#print axioms finish
#print axioms ordered
#print axioms supporting

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNewtonPath
