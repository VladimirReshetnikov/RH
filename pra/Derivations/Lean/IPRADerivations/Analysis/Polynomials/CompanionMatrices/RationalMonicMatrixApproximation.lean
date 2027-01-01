import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicMatrixAdvance
import IPRADerivations.Foundations.BoundedInductTactic

/-! # Evaluating a sequence of reduced matrix products

Bounded induction compares the polynomial loop with any sampled
recurrence on the same dimensions. A single residual bound at the
sample point pays for every reduction, including repeated matrices. -/

set_option autoImplicit false
set_option maxHeartbeats 2900000
set_option maxRecDepth 58000

namespace LeanProofs.IPRA.Analysis.RationalMonicMatrixTerms

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftResidual (close subst_close)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open GaussianRationalHorner (evaluate subst_evaluate)
open GaussianRationalMetric (bounded subst_bounded)
open RationalConstantEvaluation (evaluated)
open RationalMonicEulerQuotient (original subst_original)

variable {n : ℕ} {Γ : List (Fm PTm n)} (X V : PTm 2) (F m W A H R t D z x : PTm n)

def transitions :=
  Fm.all (lt (var 0) (Syn.shift t) ⟶ transition X V (Syn.shift F) (Syn.shift m) (Syn.shift W)
    (Syn.shift A) (Syn.shift H) (Syn.shift R) (Syn.shift t) (Syn.shift D) (Syn.shift z) (Syn.shift x) (var 0))

ipra_subst transitions [subst_transition,Syn.shift_subst,Syn.subst_shift]

theorem transition_at (j : PTm n) (edges : Γ ⊢[PRAAx] transitions X V F m W A H R t D z x)
    (hj : Γ ⊢[PRAAx] lt j t) : Γ ⊢[PRAAx] transition X V F m W A H R t D z x j := by
  ipra_elim edges at j with [hj] using [transitions,subst_transition]

variable (U : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hd : Γ ⊢[PRAAx] le one D)
    (hu : Γ ⊢[PRAAx] le (loopDemand F m W A H R t D) U)
    (hz : Γ ⊢[PRAAx] bounded z R one)
    (root : Γ ⊢[PRAAx] bounded (evaluate (original F m) z) one U)
    (init : Γ ⊢[PRAAx] close (evaluated H (entry W zero) m z) (inst2 V zero x) (entry W zero)
      zero zero one (loopPrecision F m W A H R t D zero))
    (edges : Γ ⊢[PRAAx] transitions X V F m W A H R t D z x)

include hm hd hu hz root init edges

theorem tracks_upto (u : PTm n) (h : Γ ⊢[PRAAx] le u t) :
    Γ ⊢[PRAAx] tracks V F m W A H R t D z x u := by
  ipra_binduct_upto u using [subst_tracks]
  · exact tracks_zero V F m W A H R t D z x init
  · ipra_step [ih,hj] with [hm,hd,hu,hz,root,edges,h] using [subst_tracks,subst_transitions,
      subst_loopDemand,subst_bounded,subst_evaluate,subst_original]
    have lt := le_trans hj h
    have tr := transition_at X V _ _ _ _ _ _ _ _ _ _ _ edges lt
    exact tracks_succ X V _ _ _ _ _ _ _ _ _ _ _ _ hm hd hu hz root lt tr ih

theorem loop_error :
    Γ ⊢[PRAAx] close (evaluated (iterate F m W A H t) (entry W t) m z) (inst2 V t x)
      (entry W t) zero zero one D := by
  have result := tracks_upto X V F m W A H R t D z x U hm hd hu hz root init edges t (le_refl t)
  unfold tracks at result
  ipra_rw [precision_end] at result using [subst_close]
  exact result

#print axioms subst_transitions
#print axioms transition_at
#print axioms tracks_upto
#print axioms loop_error

end LeanProofs.IPRA.Analysis.RationalMonicMatrixTerms
