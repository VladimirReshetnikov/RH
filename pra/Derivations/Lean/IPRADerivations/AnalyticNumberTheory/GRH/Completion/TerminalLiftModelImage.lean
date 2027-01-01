import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianSourceIdentity
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftImage
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftStartColumn
import IPRADerivations.Foundations.GeneratedModels.EnterTactic

/-! # Local image tests for all lift paths in a generated model

An embedded column of a rational frame has canonical entries. The
identity projection at level zero therefore fixes the actual input
code, independently of the choice of column and row offset. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 23000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftKernel.Program

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GeneratedModels (Generated theory mem_and_iff)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open GaussianRationalRightMapRank (subst_rightMap)
open RationalProjectedEnergy.Regular.Span (matrix_canonical)
open SpreadCodedMatrixAlgebra (matId rightMap_id_left)
open SpreadMatrixTrace (subst_same)
open TerminalLiftTuple (count subst_count digit)

variable {n : ℕ} {Γ : List (Fm PTm n)} (s : Program) (P : PTm 2)

theorem column_initial (Y c a : PTm 2) (x p : PTm n)
    (id : Γ ⊢[PRAAx] inst2 P zero x ≐ matId (s.width x zero)) :
    let f := s.fromColumn Y c a
    Γ ⊢[PRAAx] f.atLevel P x zero (f.start x p) := by
  dsimp only [atLevel,start]
  ipra_rw [id,s.source_at Y c a (digit s.radix x p zero) x] using [subst_same,subst_rightMap]
  exact rightMap_id_left _ _ _ (matrix_canonical _ _ _)

theorem column_carries_all {M : PRAModel} {z : M.V} (Y c a : PTm 2) (x m : PTm 1)
    (gen : Generated M z) (id : (inst2 P zero x ≐ matId (s.width x zero)) ∈ theory M z)
    (step : ∀ p, lt p (count s.radix x m) ∈ theory M z →
      ∀ j, lt j m ∈ theory M z → s.carriesAt P x p j ∈ theory M z) :
    (s.fromColumn Y c a).carriesAll P x m ∈ theory M z := by
  unfold carriesAll
  ipra_model_enter gen [p,hp] using [subst_count,subst_carriesPath]
  rw [carriesPath,mem_and_iff]
  constructor
  · ipra_derive [id]
    exact s.column_initial P Y c a x p id
  · ipra_model_enter gen [j,hj] using [subst_carriesAt]
    exact step p hp j hj

#print axioms column_initial
#print axioms column_carries_all

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftKernel.Program
