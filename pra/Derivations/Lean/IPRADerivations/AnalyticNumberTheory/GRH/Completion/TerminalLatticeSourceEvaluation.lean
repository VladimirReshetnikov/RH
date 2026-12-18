import IPRADerivations.Analysis.Polynomials.Horner.Perturbation.GaussianRationalHornerAccuracy
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSourceShared

/-! The variation of a polynomial on the fixed root disk controls
all later readings, including the scalar multiplying the class of
the corrected element. Only polynomial and scalar entries are used
to set the precision. -/

set_option autoImplicit false
set_option maxHeartbeats 390000
set_option maxRecDepth 7100

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSource

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open GaussianRationalHorner (evaluate)
open GaussianRationalMetric (bounded distanceBounded)
open TerminalGeneratorHankel (images)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def accuracy (C H d : PTm n) := GaussianRationalVariableHornerBudget.accuracy C H d

ipra_subst accuracy [GaussianRationalVariableHornerBudget.subst_accuracy]

theorem accuracy_positive (C H d : PTm n) (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] le one (accuracy C H d) :=
  GaussianRationalVariableHornerBudget.accuracy_positive C H d hd

theorem evaluation (C H d x y : PTm n) (hd : Γ ⊢[PRAAx] le one d)
    (hx : Γ ⊢[PRAAx] bounded x H one) (hy : Γ ⊢[PRAAx] bounded y H one)
    (u : Γ ⊢[PRAAx] distanceBounded x y one (accuracy C H d)) :
    Γ ⊢[PRAAx] distanceBounded (evaluate C x) (evaluate C y) one d :=
  GaussianRationalVariableHornerBudget.evaluation C H d x y hd hx hy u

theorem at_label (F m C d r s i : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (rank : Γ ⊢[PRAAx] TerminalEulerRank.test F m)
    (hd : Γ ⊢[PRAAx] le one d)
    (hr : Γ ⊢[PRAAx] le (accuracy C (radius F m) d) r)
    (hs : Γ ⊢[PRAAx] le (accuracy C (radius F m) d) s)
    (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] distanceBounded (evaluate C (entry (observed F m r) i))
      (evaluate C (entry (observed F m s) i)) one d := by
  have h := observed_labels F m _ r s hm rank (accuracy_positive _ _ _ hd) hr hs
  have a := (observed_data F m r hm rank).andE₂.andE₁
  have b := (observed_data F m s hm rank).andE₂.andE₁
  ipra_specialize a at i as x with [hi] using [images]
  ipra_specialize b at i as y with [hi] using [images]
  ipra_specialize h at i as u with [hi] using [TerminalLatticeChart.labels]
  exact evaluation _ _ _ _ _ hd x y u

#print axioms evaluation
#print axioms at_label

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSource
