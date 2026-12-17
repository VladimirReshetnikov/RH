import IPRADerivations.Analysis.LinearAlgebra.Local.RationalGraphRatio
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicScalarAction
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexScalarUnit
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexValues
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexUnitTests

/-! # Two local preimages from one graph index

Apply the transpose change to the adjoint stack and the direct change
to the other stack. Both inverse prices use the divisor of the same
graph, before taking the outer power. -/

set_option autoImplicit false
set_option maxHeartbeats 300000
set_option maxRecDepth 7900

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexSplit

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalRowIndependence (transpose)
open Primes (prime)
open RationalArithmetic (multiply)
open RationalBlockTriangular (determinant_transpose)
open RationalConstantMatrix (padded)
open RationalDeterminantPrimeIntegral (integral)
open RationalGraphColumns (divisor S graph_ratio graph_ratio_transpose)
open RationalLocalClearing (valuesAt)
open RationalMonicAction (padded_action)
open RationalPrimeValuation (ratio nonzero congr_value)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open SignedGammaWindowSelection.Grid (scalarAt)
open TerminalCorrectedGram (Data)
open TerminalIndexedCompanion (unit)
open TerminalIndexEffective (request)
open TerminalOriginalPrimeExponent (SourceData)

variable {n : ℕ} {Γ : List (Fm PTm n)} (s : SourceData) (τ h : PTm 1)

def preimage (p c m A k : PTm n) :=
  dilate (multiply (ratio p c zero) (RationalDivision.reciprocal (determinant A k))) (unit m) m

theorem padded_unit (a : Data n) (k p x A d : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one a.degree)
    (nz : Γ ⊢[PRAAx] nonzero (determinant A k))
    (paid : Γ ⊢[PRAAx] integral p (multiply (ratio p (request s one τ h p x) zero)
      (RationalDivision.reciprocal (determinant A k)))) :
    Γ ⊢[PRAAx] containsUnit s τ h a k p x (padded A k d) d
      (preimage p (request s one τ h p x) a.degree A k) :=
  rational_unit p _ a.F _ _ _ hp hm nz paid (padded_action a.modulus a.degree A k d hm)

theorem graph_preimages (a : Data n) (p x W L k d : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one a.degree)
    (price : Γ ⊢[PRAAx] valuesAt (divisor W L k) (request s one τ h (var 0) (Syn.shift x))) :
    let B := S W L k
    let A := transpose B k k
    let c := request s one τ h p x
    Γ ⊢[PRAAx] containsUnit s τ h a k p x (padded A k d) d (preimage p c a.degree A k) ⋏
      containsUnit s τ h a k p x (padded B k d) d (preimage p c a.degree B k) := by
  intro B A c
  have bound := SpreadRamifiedIndex.request_at s τ h hp price
  ipra_rcases RationalGraphColumns.spec (Γ := Γ) W L k as ⟨_,_,_,_,_,nz⟩
  have nzT := (congr_value p _ _ hp nz (determinant_transpose B k)).andE₁
  exact .andI (padded_unit s τ h a k p x A d hp hm nzT (graph_ratio_transpose W L k c hp bound))
    (padded_unit s τ h a k p x B d hp hm nz (graph_ratio W L k c hp bound))

theorem graph_tests (P r u : PTm 1) (G V : PTm 2) (a : Data n) (p x W L d T U : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one a.degree)
    (price : Γ ⊢[PRAAx] valuesAt (divisor W L (scalarAt r x)) (request s one τ h (var 0) (Syn.shift x)))
    (cols : Γ ⊢[PRAAx] TerminalWeightedPrice.pair p (scalar p (-s.rounded.val p x))
      (scalarAt r x) a.modulus a.degree T U a.rowCount a.columnCount a.entryDegree)
    (f : let k := scalarAt r x
         let B := S W L k
         Γ ⊢[PRAAx] identity a k T U (padded (transpose B k k) k d) d (padded B k d) d) :
    let k := scalarAt r x
    let B := S W L k
    let i := ZT.ofNat (request s P τ h p x)
    Γ ⊢[PRAAx] tests s P τ h r u (ZB.ofNat G) (ZB.ofNat V) a p x T U
      (solve a k (padded (transpose B k k) k d) d) (solve a k (padded B k d) d) i i := by
  intro k B i
  have hits := graph_preimages s τ h a p x W L k d hp hm price
  exact tests_of_units s P τ h r u G V a p x T U _ _ _ _ _ _ hp hm (.andI cols (.andI f hits))

#print axioms graph_tests
#print axioms padded_unit
#print axioms graph_preimages

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexSplit
