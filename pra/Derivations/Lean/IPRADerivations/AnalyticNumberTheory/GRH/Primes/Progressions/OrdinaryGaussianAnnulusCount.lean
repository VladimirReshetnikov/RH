import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryGaussianAnnulusSteps

/-! The telescoping transition count is at most one, including
non-strictly increasing sequences of inverse radii. -/

set_option autoImplicit false
set_option maxHeartbeats 125000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryGaussianRates.Annulus

open_ipra exports
open LeanProofs.IPRA.Foundations.FiniteAvoidance
open LeanProofs.IPRA.Signum (sg sg_zero sg_succ)

variable {n : ℕ} {Γ : List (Fm PTm n)} {a b A j N p i : PTm n}

variable (d R : PTm 2)

def data (A x y : PTm n) := pairT A (pairT x y)

def amount (i j x y : PTm n) := inst2 d i x * inst2 R j y * inst2 R j y

def increasing (T y : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift T) ⟶ le (inst2 R (var 0) (Syn.shift y))
    (inst2 R (succ (var 0)) (Syn.shift y)))

ipra_subst data
ipra_subst amount
ipra_subst increasing [LeanProofs.IPRA.AnalyticNumberTheory.Fermat.subst_up_shift',Syn.up]

def bad : PTm 3 :=
  let A := fstT (var 2)
  let x := fstT (sndT (var 2))
  let y := sndT (sndT (var 2))
  step A (amount d R (var 1) (var 0) x y) (amount d R (var 1) (succ (var 0)) x y)

theorem bad_at (i j A x y : PTm n) :
    Γ ⊢[PRAAx] inst3 (bad d R) j i (data A x y) ≐
      step A (amount d R i j x y) (amount d R i (succ j) x y) := by
  unfold data
  ipra_eval [bad,subst_amount,subst_step]

theorem col_at (i j A x y : PTm n) :
    Γ ⊢[PRAAx] inst2 (colB (aB (bad d R))) j (pairT i (data A x y)) ≐
      sg (step A (amount d R i j x y) (amount d R i (succ j) x y)) := by
  rw [inst2_colB,inst3_aB]
  ipra_rw [fst_pair,snd_pair,bad_at d R]

theorem monotone (i j x y : PTm n) (h : Γ ⊢[PRAAx] le (inst2 R j y) (inst2 R (succ j) y)) :
    Γ ⊢[PRAAx] le (amount d R i j x y) (amount d R i (succ j) x y) :=
  Common.mul_le_mul (mul_le_mul_left _ h) h

theorem telescope (i T A x y : PTm n) (h : Γ ⊢[PRAAx] increasing R T y) :
    Γ ⊢[PRAAx] le (colCount (bad d R) T i (data A x y)) (hit A (amount d R i T x y)) := by
  unfold colCount
  ipra_induct_upto T (le_QF _ _) using [subst_data,subst_hit,subst_amount]
  · exact le_congr (sum_zero _ _).eqSymm (.eqRefl _) (zero_le _)
  · ipra_step [ih,hj] using [subst_data,subst_hit,subst_amount]
    have r := rises (Syn.shift A) (monotone d R (Syn.shift i) (var 0) (Syn.shift x) (Syn.shift y)
      (h.allOpen.wk2.impE hj))
    exact le_congr ((sum_succ _ _ _).eqTrans (congrAdd (.eqRefl _) (col_at d R _ _ _ _ _))).eqSymm
      r (add_le_add_right _ ih)

theorem once (i T A x y : PTm n) (h : Γ ⊢[PRAAx] increasing R T y) :
    Γ ⊢[PRAAx] le (colCount (bad d R) T i (data A x y)) one := by
  refine le_trans (telescope d R i T A x y h) ?_
  ipra_rcases bit A (amount d R i T x y) as z | z
  · exact le_congr z.eqSymm (.eqRefl _) (zero_le _)
  · exact le_congr z.eqSymm (.eqRefl _) (le_refl _)

#print axioms once

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryGaussianRates.Annulus
