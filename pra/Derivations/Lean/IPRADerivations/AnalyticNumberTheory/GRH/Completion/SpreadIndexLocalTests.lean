import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMeasuredReadout
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexSelection

/-! # Uniform budgets from the local tests

The source bases and the projection live outside the prime binder.
Frames, lift witnesses, projection weights and restrictions can all
vary with the prime. Use a single list of inputs per enlarged class. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.RepeatedTables (subst_repeatEach)
open Primes (prime)
open RationalBlockProjection (rotation_laws subst_rotations)
open RationalCyclicAction (candidates subst_product weightedProjection ramifiedScale)
open RationalFullRankSolver (tested)
open RationalGreedySubspaceSelection (greedy199Param subst_greedy199Param translateBlockBody)
open RationalLocalClearing (allBudgets localBudget localBudget_test subst_localBudget)
open RationalMatrixAlgebra (matMul subst_matMul)
open SourceCoefficientReductionCellDiagram (cellDiagram subst_cellDiagram)
open TerminalReferenceGram (count subst_count)
open TerminalSourceFamilyTable (columns subst_columns)
open RationalLocalClearing (Readout)
open SpreadColumnBasis (listInputs sumWidth degreeRoom scalarMoves scalarBasis scalarTest
  scalar_gauges repeated_inputs tested_classes subst_sumWidth subst_sumBasis subst_degreeRoom)

variable {n : ℕ} {Γ : List (Fm PTm n)}

structure PrimeData (n : ℕ) where
  target : Readout n
  C : PTm n
  Q : PTm n
  weights : PTm n
  factor : PTm n
  lift : PTm n
  level : LevelMap n
  aug : Augmentation n

def localTests (I : Index n) (U : PTm 2) (p S q c Y X k f J z B R L m N y P Z s : PTm n)
    (a : PrimeData n) :=
  let T := scalarMoves S q c z f B
  let F := scalarTest p S q c a.C a.Q k f z B
  listInputs p S q c Y X a.C a.Q k f J B ⋏
    a.target.checks U p R L m N y ⋏
    weightedProjection U p P a.weights a.factor m N y ⋏
    ramifiedScale Z T a.factor a.lift m s f ⋏
    checks I a.level a.aug p a.target.F a.lift F T m s (succ z) f

def pool (S q c Y X k f z B P Z m s : PTm n) :=
  let T := scalarMoves S q c z f B
  matMul (candidates P Z T m s f) (scalarBasis S q c Y X k f z B) m s s

ipra_subst pool [subst_matMul,candidates,subst_product,scalarMoves,subst_rotations,subst_count,
  subst_cellDiagram,subst_columns,scalarBasis,subst_sumBasis,subst_repeatEach]

variable {I : Index n} {U : PTm 2} {p S q c Y X k f J z B R L m N y P Z s A W H : PTm n}

theorem local_budget (G : PTm n) {a : PrimeData n}
    (hp : Γ ⊢[PRAAx] prime p)
    (dim : Γ ⊢[PRAAx] s ≐ sumWidth S q c (pw (succ z) f * B))
    (room : Γ ⊢[PRAAx] degreeRoom S q c k f J A W H)
    (h : Γ ⊢[PRAAx] localTests I U p S q c Y X k f J z B R L m N y P Z s a) :
    Γ ⊢[PRAAx] localBudget (translateBlockBody U) p R L N m s
      (greedy199Param G zero (pool S q c Y X k f z B P Z m s) m s y) (allowance I p f s) := by
  dsimp only [localTests] at h
  ipra_rcases h as ⟨inputs,read,proj,scale,lift⟩
  have src := scalar_gauges hp room.andE₁ room.andE₂.andE₁ dim (.eqRefl _) inputs
  have laws := rotation_laws z f B (count (cellDiagram S q c) (columns S)) dim
  have data := index_restriction I a.level a.aug hp lift
  have cost := a.target.measured_budget (G := G) hp read src.andE₁ src.andE₂ laws.andE₁
    laws.andE₂.andE₁ proj scale data.andE₁ data.andE₂
  have family := tested_classes hp dim room (repeated_inputs (pw_one_le (Common.one_le_succ z) f) inputs)
  unfold tested at family
  exact localBudget_test hp src.andE₁ family.andE₂.andE₂.andE₂ cost.andE₂

def everyPrime (I : Index n) (U : PTm 2) (S q c Y X k f J z B R L m N y P Z s : PTm n)
    (a : PrimeData (n+1)) :=
  Fm.all (prime (var 0) ⟶ localTests I.shift U (var 0) (Syn.shift S) (Syn.shift q)
    (Syn.shift c) (Syn.shift Y) (Syn.shift X) (Syn.shift k) (Syn.shift f) (Syn.shift J)
    (Syn.shift z) (Syn.shift B) (Syn.shift R) (Syn.shift L) (Syn.shift m) (Syn.shift N)
    (Syn.shift y) (Syn.shift P) (Syn.shift Z) (Syn.shift s) a)

theorem all_budgets (G : PTm n) {a : PrimeData (n+1)}
    (dim : Γ ⊢[PRAAx] s ≐ sumWidth S q c (pw (succ z) f * B))
    (room : Γ ⊢[PRAAx] degreeRoom S q c k f J A W H)
    (h : Γ ⊢[PRAAx] everyPrime I U S q c Y X k f J z B R L m N y P Z s a) :
    Γ ⊢[PRAAx] allBudgets (translateBlockBody U) R L N m s
      (greedy199Param G zero (pool S q c Y X k f z B P Z m s) m s y) (price I f s) := by
  unfold allBudgets
  ipra_enter [hp] with [dim,room] using [subst_localBudget,subst_greedy199Param,subst_pool,
    subst_sumWidth,subst_degreeRoom]
  exact local_budget _ hp dim room (h.allOpen.wk.impE hp)

#print axioms local_budget
#print axioms all_budgets

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex
