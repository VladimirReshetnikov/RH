import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianRationalTransposeRank
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalCorrectedProducer

/-! One original rank computation per local basis suffices. No
separate rank test on a transpose or input action matrix is needed. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalRankNullityCriterion (rank)
open GaussianRationalTransposeRank (embedded)
open Primes (prime)
open RationalRowSpanGaussianEmbedding (matrix)
open SignedGammaWindowSelection.Grid (scalarAt)
open TerminalLocalCells (priced)
open TerminalLocalConjugation (program)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalSourceGain (copiesAt)

namespace TerminalLocalSingleRank

variable {n : ℕ} {Γ : List (Fm PTm n)}

def full (B m : PTm n) := rank (matrix B m m) m m ≐ m

def tests (a E : ZB) (A m F : PTm 1) (B : PTm 2) (N x : PTm n) :=
  let z := Syn.shift x
  Fm.all (lt (var 0) (Syn.shift N) ⟶ prime (var 0) ⟶
    full (inst2 B (var 0) z) (scalarAt m z) ⋏
    priced a E F (var 0) (scalarAt m z) z (inst2 (program A m F B) (var 0) z))

theorem checked (a E : ZB) (A m F : PTm 1) (B : PTm 2) (N x : PTm n)
    (h : Γ ⊢[PRAAx] tests a E A m F B N x) :
    Γ ⊢[PRAAx] TerminalLocalConjugation.tests a E A m F B N x := by
  dsimp only [TerminalLocalConjugation.tests]
  ipra_enter [hi,hp]
  have row := (h.allOpen.wk.wk.impE hi).impE hp
  exact .andI (.andI row.andE₁ (embedded _ _ row.andE₁)) row.andE₂

end TerminalLocalSingleRank

namespace TerminalCorrectedProducer.Input

variable {Γ : List (Fm PTm 1)} (a : Input) (r : PTm 1) (s : SourceData)

def localTests :=
  let z := a.chart r
  TerminalLocalSingleRank.tests (copiesAt s r) z.charges z.A z.degree z.power z.basis (z.extent s) (var 0)

theorem finite_of_tests (h : Γ ⊢[PRAAx] a.localTests r s) : Γ ⊢[PRAAx] a.finite r s :=
  TerminalLocalSingleRank.checked _ _ _ _ _ _ _ _ h

#print axioms finite_of_tests

end TerminalCorrectedProducer.Input
end LeanProofs.IPRA.AnalyticNumberTheory.GRH
