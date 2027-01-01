import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicMatrixDemand

/-! # Comparing one stage of the polynomial and sampled matrix products

The sampled matrices and columns may depend on the same external
input. The polynomial iterates and their error schedule do not use
that input or the particular approximate root. -/

set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 42000

namespace LeanProofs.IPRA.Analysis.RationalMonicMatrixTerms

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftResidual (close subst_close)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRowGramVariation (entriesClose subst_entriesClose)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianRationalHorner (evaluate)
open GaussianRationalMetric (bounded)
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open RationalConstantEvaluation (evaluated subst_evaluated)
open RationalMonicEulerQuotient (original)

variable {n : ℕ} {Γ : List (Fm PTm n)} (X V : PTm 2) (F m W A H R t D z x : PTm n)

def tracks (j : PTm n) :=
  close (evaluated (iterate F m W A H j) (entry W j) m z) (inst2 V j x) (entry W j)
    zero zero one (loopPrecision F m W A H R t D j)

def transition (j : PTm n) :=
  let r := entry W (succ j)
  let k := entry W j
  entriesClose (matrixAt (entry A j) r k m z) (inst2 X j x) r k one (loopPrecision F m W A H R t D j) ⋏
    inst2 V (succ j) x ≐ rightMap (inst2 X j x) (inst2 V j x) r k one

ipra_subst tracks [subst_close,subst_evaluated,subst_iterate,subst_entry,subst_inst2,subst_loopPrecision,one]
ipra_subst transition [subst_entriesClose,subst_matrixAt,subst_entry,subst_loopPrecision,
  subst_rightMap,subst_inst2,one]

theorem tracks_zero
    (init : Γ ⊢[PRAAx] close (evaluated H (entry W zero) m z) (inst2 V zero x) (entry W zero)
      zero zero one (loopPrecision F m W A H R t D zero)) :
    Γ ⊢[PRAAx] tracks V F m W A H R t D z x zero := by
  unfold tracks
  ipra_rw [iterate_zero] using [subst_close,subst_evaluated]
  exact init

theorem tracks_succ (U j : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hd : Γ ⊢[PRAAx] le one D)
    (hu : Γ ⊢[PRAAx] le (loopDemand F m W A H R t D) U)
    (hz : Γ ⊢[PRAAx] bounded z R one)
    (root : Γ ⊢[PRAAx] bounded (evaluate (original F m) z) one U)
    (hj : Γ ⊢[PRAAx] lt j t) (law : Γ ⊢[PRAAx] transition X V F m W A H R t D z x j)
    (ih : Γ ⊢[PRAAx] tracks V F m W A H R t D z x j) :
    Γ ⊢[PRAAx] tracks V F m W A H R t D z x (succ j) := by
  have edge := law.andE₁
  unfold tracks at ih ⊢
  ipra_rw [precision_step F m W A H R t D j hj] at edge using [subst_entriesClose]
  ipra_rw [precision_step F m W A H R t D j hj] at ih using [subst_close]
  ipra_rw [iterate_succ,law.andE₂] using [subst_close,subst_evaluated]
  exact perturbed_step F m (entry A j) (entry W (succ j)) (entry W j) (iterate F m W A H j)
    R z _ U _ _ hm (loopPrecision_pos _ _ _ _ _ _ _ _ _ hd)
      (le_trans (reduction_le _ _ _ _ _ _ _ _ _ hj) hu) hz root edge ih

#print axioms subst_tracks
#print axioms subst_transition
#print axioms tracks_zero
#print axioms tracks_succ

end LeanProofs.IPRA.Analysis.RationalMonicMatrixTerms
