import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianJacobiSearch
import IPRADerivations.Foundations.Iteration

/-! # Iterating the computed Jacobi step and recording its trajectory -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.Analysis.GaussianJacobi

open_ipra
open LeanProofs.IPRA.Foundations.BoundedPairSearch (limit subst_limit)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence sequence_decode)
open LeanProofs.IPRA.Foundations.TraceInvariant (run run_zero run_succ)
open LeanProofs.IPRA.Foundations.Iteration (orbit orbit_at subst_run)
open GaussianMatrixEnergy (column subst_column)
open GaussianRationalRelativeNormAlgebra (tolerance_nonneg)
open RationalDivision (subtract)
open RationalJacobi (cosine sine rotation pivot_positive subst_cosine subst_sine subst_rotation)
open RationalMatrixAlgebra (isLt isLt_of_lt isLt_of_le condVal condVal_one condVal_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)} {T U m k Q j N : PTm n}

def advance (T m k Q : PTm n) :=
  let w := pick T m k Q
  condVal (isLt w (limit k k)) (rotate T m k (fstT w) (sndT w)) T

ipra_subst advance [subst_rotate,subst_pick,subst_limit]

theorem advance_active (h : Γ ⊢[PRAAx] lt (pick T m k Q) (limit k k)) :
    let w := pick T m k Q
    Γ ⊢[PRAAx] advance T m k Q ≐ rotate T m k (fstT w) (sndT w) :=
  condVal_one (isLt_of_lt h)

theorem advance_finished (h : Γ ⊢[PRAAx] finished T m k Q) :
    Γ ⊢[PRAAx] advance T m k Q ≐ T := condVal_zero (isLt_of_le h)

def advanceBody : PTm 2 :=
  advance (var 0) (fstT (var 1)) (fstT (sndT (var 1))) (sndT (sndT (var 1)))

def iterate (T m k Q j : PTm n) := run advanceBody j T (pairT m (pairT k Q))

ipra_subst iterate [subst_run]

theorem iterate_zero (T m k Q : PTm n) : Γ ⊢[PRAAx] iterate T m k Q zero ≐ T :=
  run_zero _ _ _

theorem iterate_succ (T m k Q j : PTm n) :
    Γ ⊢[PRAAx] iterate T m k Q (succ j) ≐ advance (iterate T m k Q j) m k Q := by
  refine (run_succ advanceBody j T (pairT m (pairT k Q))).eqTrans ?_
  simp only [advanceBody,inst2,subst_advance,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_pair_simp using [subst_advance]

/-- The nontrivial branch consists of an optional phase change and
a two-column rotation, with a proof that its coefficients are normalized. -/
def legalMove (T U m k Q : PTm n) :=
  let w := pick T m k Q
  let i := fstT w
  let l := sndT w
  let V := orient T m k i l
  let p := pivotValue T m k i l
  let h := subtract (column V m i) (column V m l)
  (U ≐ T) ⋎ (lt i k ⋏ lt l k ⋏ neg (i ≐ l) ⋏ rotation (cosine h p) (sine h p) ⋏
    (U ≐ rotate T m k i l))

ipra_subst legalMove [subst_pick,subst_orient,subst_pivotValue,subst_column,subst_rotation,
  subst_cosine,subst_sine,subst_rotate]

theorem legal_advance (hq : Γ ⊢[PRAAx] le one Q) (h : Γ ⊢[PRAAx] U ≐ advance T m k Q) :
    Γ ⊢[PRAAx] legalMove T U m k Q := by
  let w := pick T m k Q
  ipra_cases (lt_or_le w (limit k k)) as [act,stop] with [hq,h]
  · have hl := pick_sound act
    have hi := hl.andE₁
    have hj := hl.andE₂.andE₁
    have ne := hl.andE₂.andE₂.andE₁
    have hp := pivot_positive (tolerance_nonneg one hq) (pivot_large hi hj ne hl.andE₂.andE₂.andE₂)
    refine .orI₂ (.andI hi (.andI hj (.andI ne (.andI ?_ (h.eqTrans (advance_active act))))))
    exact (RationalJacobi.step _ hp).andE₁
  · exact .orI₁ (h.eqTrans (advance_finished stop))

def trajectory (T m k Q N : PTm n) :=
  sequence (orbit advanceBody) (succ N) (pairT T (pairT m (pairT k Q)))

ipra_subst trajectory

theorem trajectory_at (T m k Q : PTm n) (hj : Γ ⊢[PRAAx] le j N) :
    Γ ⊢[PRAAx] entry (trajectory T m k Q N) j ≐ iterate T m k Q j :=
  (sequence_decode (orbit advanceBody) (x := pairT T (pairT m (pairT k Q)))
    (Order.lt_succ_of_le hj)).eqTrans (orbit_at _ _ _ _)

theorem trajectory_start (T m k Q N : PTm n) :
    Γ ⊢[PRAAx] entry (trajectory T m k Q N) zero ≐ T :=
  (trajectory_at T m k Q (zero_le N)).eqTrans (iterate_zero _ _ _ _)

theorem trajectory_move (T m k : PTm n) (hq : Γ ⊢[PRAAx] le one Q) (hj : Γ ⊢[PRAAx] lt j N) :
    let r := trajectory T m k Q N
    Γ ⊢[PRAAx] legalMove (entry r j) (entry r (succ j)) m k Q := by
  have h := (trajectory_at T m k Q (le_of_lt hj)).eqSymm
  apply legal_advance hq
  refine ((trajectory_at T m k Q (show Γ ⊢[PRAAx] le (succ j) N from hj)).eqTrans
    (iterate_succ _ _ _ _ _)).eqTrans ?_
  ipra_congr (advance (var 0) (var 1) (var 2) (var 3) : PTm 4)
    with [h,.eqRefl m,.eqRefl k,.eqRefl Q] using [subst_advance]

#print axioms subst_advance
#print axioms subst_iterate
#print axioms subst_legalMove
#print axioms subst_trajectory
#print axioms advance_active
#print axioms advance_finished
#print axioms iterate_zero
#print axioms iterate_succ
#print axioms legal_advance
#print axioms trajectory_at
#print axioms trajectory_start
#print axioms trajectory_move

end LeanProofs.IPRA.Analysis.GaussianJacobi
