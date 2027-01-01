import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicMatrixPaths
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicMatrixPathDemand
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSamplePairDefect
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftPolynomialPath

/-! # A common sample for all the polynomial paths at all addresses

The root demand includes the discarded quotients of every reduction.
After meeting that demand only the seed and edge comparisons are needed
at the chosen label. -/

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 47000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftKernel.Program

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GeneratedModels (Generated theory)
open LeanProofs.IPRA.Foundations.MasterCertificate renaming entry → item
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open RationalConstantEvaluation (evaluated subst_evaluated)
open RationalMonicMatrixTerms (matrixAt loopPrecision paths paths_at pathsDemand pathsDemand_pos loop_le)
open TerminalLatticeSample.Pairing (root root_bounds)
open TerminalLatticeSource (radius)
open TerminalLiftResidual (close subst_close)
open TerminalRowGramVariation (entriesClose)

variable {M : PRAModel} {z : M.V} (s : Program) (x p F m W t L P k D μ i : PTm 1)

def matrixChecks (M : PRAModel) (z : M.V) :=
  let w := root F m μ i
  let c := item (item L k) p
  let A := fstT c
  let H := sndT c
  let q := loopPrecision F m W A H (radius F m) t D
  ∀ j, lt j t ∈ theory M z →
    entriesClose (matrixAt (item A j) (item W (succ j)) (item W j) m w) (s.matrix s.jet x p j)
      (item W (succ j)) (item W j) one (q j) ∈ theory M z

def edgeChecks (M : PRAModel) (z : M.V) :=
  let w := root F m μ i
  let c := item (item L k) p
  let A := fstT c
  let H := sndT c
  let q := loopPrecision F m W A H (radius F m) t D
  close (evaluated H (item W zero) m w) (s.start x p) (item W zero) zero zero one (q zero) ∈ theory M z ∧
  s.matrixChecks x p F m W t L k D μ i M z

theorem path_at_address (N : PTm 1) (gen : Generated M z)
    (hd : le one D ∈ theory M z)
    (rank : TerminalEulerRank.test F m ∈ theory M z)
    (fine : le (pathsDemand F m W t L P (radius F m) D) μ ∈ theory M z)
    (hi : lt i m ∈ theory M z) (hk : lt k (length L) ∈ theory M z) (hp : lt p P ∈ theory M z)
    (dims : ∀ j, le j t ∈ theory M z → (item W j ≐ s.width x j) ∈ theory M z)
    (last : (item W t ≐ N) ∈ theory M z)
    (checks : s.edgeChecks x p F m W t L k D μ i M z) :
    close (evaluated (item (item (paths F m W t L P) k) p) N m (root F m μ i))
      (s.value x p t) N zero zero one D ∈ theory M z := by
  let U := pathsDemand F m W t L P (radius F m) D
  have hroot := ipra_fact [hi,rank,fine] =>
    root_bounds F m μ i U hi rank (pathsDemand_pos _ _ _ _ _ _ _ _) fine
  have step := s.polynomial_path x p F m W (fstT (item (item L k) p)) (sndT (item (item L k) p))
    (radius F m) t D (root F m μ i) U gen (ipra_fact [hi] => le_trans (Common.one_le_succ _) hi) hd
    (ipra_fact [hk,hp] => loop_le F m W t L P (radius F m) D k p hk hp)
    (ipra_fact [hroot] => hroot.andE₁) (ipra_fact [hroot] => hroot.andE₂) dims checks.1 checks.2
  ipra_derive [step,hk,hp,last]
  ipra_rw [paths_at F m W t L P k p hk hp,← last] using [subst_close,subst_evaluated]
  exact step

#print axioms path_at_address

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftKernel.Program
