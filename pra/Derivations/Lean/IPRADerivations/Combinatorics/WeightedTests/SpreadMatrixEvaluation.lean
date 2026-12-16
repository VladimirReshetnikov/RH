import IPRADerivations.Combinatorics.WeightedTests.SpreadMatrixForm
import IPRADerivations.Combinatorics.WeightedTests.SpreadResidueMean

/-! # Match the orbit pairing with the coordinate pairing of one block -/

set_option autoImplicit false
set_option maxHeartbeats 680000

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open SpreadResidueMean (array array_at)
open SpreadResidueOrbit (evaluate subst_evaluate)
open SpreadResidueAxes (query subst_query)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {D X Y R Q : PTm 2} {G q k s t v : PTm n}

def evaluation (D X Y R : PTm 2) (q k s t v : PTm n) :=
  Fm.all (lt (var 0) (pw (Syn.shift q) (Syn.shift k)) ⟶
    evaluate D X Y (Syn.shift s)
      (query (Syn.shift v) (var 0) (pairT (Syn.shift k) (Syn.shift t))) ≐
    rem (dot (Syn.shift q) (Syn.shift k) (var 0)
      (blockImage R (Syn.shift q) (Syn.shift k) (Syn.shift s) (Syn.shift t) (Syn.shift v)))
        (Syn.shift q))

def evaluations (D X Y R : PTm 2) (G q k t v : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift G) ⟶ evaluation D X Y R (Syn.shift q)
    (Syn.shift k) (var 0) (Syn.shift t) (Syn.shift v))

ipra_subst evaluation [Syn.subst_shift,Syn.shift_subst]
ipra_subst evaluations [Syn.subst_shift,Syn.shift_subst]

theorem detects_of_evaluation (read : Γ ⊢[PRAAx] inst2 Q zero t ≐ q)
    (h : Γ ⊢[PRAAx] evaluation D X Y R q k s t v) :
    Γ ⊢[PRAAx] detects (colB (array D X Y)) (matrixForm R Q) (pw q k) q (argument s v k t) := by
  unfold detects
  ipra_enter [hi] with [read] using [subst_inst2,subst_argument]
  ipra_rw [matrixForm_at R _ _ _ _ read]
  unfold argument
  rw [inst2_colB]
  ipra_rw [fst_pair _ _,snd_pair _ _,array_at _ _ _ _ _ _ _] using [subst_inst3]
  have e := h.allOpen.wk.impE hi
  ipra_rw [e] using [subst_eqb]

theorem rows_of_evaluations (read : Γ ⊢[PRAAx] inst2 Q zero t ≐ q)
    (hq : Γ ⊢[PRAAx] le one q) (h : Γ ⊢[PRAAx] evaluations D X Y R G q k t v) :
    Γ ⊢[PRAAx] linearRows (array D X Y) (matrixForm R Q) G q v k t := by
  unfold linearRows
  ipra_enter [hs] with [read,hq] using [subst_inst2,subst_linearTest]
  exact .andI (detects_of_evaluation read (h.allOpen.wk.impE hs)) (matrix_linear _ _ _ _ read hq)

#print axioms rows_of_evaluations

end LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot
