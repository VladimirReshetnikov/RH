import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicRadicalMultiplication
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.MaximalOrderRadicalIndex

/-! # A cyclic index criterion for the computed radical and base tables

The lower order uses a single block. Its products never cross the
degree, so the radicand slot can be zero. Both orders use the constant
monomial for the unit and a bound computed from the table itself. -/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2200000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open CyclotomicPowerColumn (multiplication multiplication_entry)
open RationalMatrixAlgebra (matEq matEq_refl matMul)
open RationalStarAlgebraTraceForm (stdCol)

def powerOrder (N L A d : PTm 1) : OrderProgram :=
  let E := multiplication N L A d
  ⟨E,stdCol d zero,d,basisBound E d⟩

def radicalOrder (N L A : PTm 1) := powerOrder N L A (N * phi L)

def cyclotomicOrder (L : PTm 1) := powerOrder one L zero (phi L)

variable {M : PRAModel} {x : M.V} {S P L N A B C r : PTm 1}

theorem CyclicInclusion.index_of_computed_radical
    (c : CyclicInclusion M x (radicalOrder N L A) (cyclotomicOrder L) S P (RationalFirstBlock.inclusion N (phi L)) N)
    (f : Separates M x (radicalOrder N L A).enlarged.E
      (transportMatrix (radicalOrder N L A) (radicalOrder N L A) S) (N * phi L) N B C r)
    (orig : matEq (matMul S (RationalFirstBlock.inclusion N (phi L)) (N * phi L) (N * phi L) (phi L))
      (RationalFirstBlock.inclusion N (phi L)) (N * phi L) (phi L) ∈ theory M x)
    (hL : le (succ two) L ∈ theory M x) :
    le N (maximalCyclicQuotient (radicalOrder N L A) (cyclotomicOrder L) S P N).card ∈ theory M x := by
  refine c.index_of_radical (A := A) f orig hL ?_ ?_ ?_
  · ipra_derive []
    exact matEq_refl _ _ _
  · ipra_derive []
    exact .eqRefl _
  · intro i k hi hk
    ipra_derive [hi,hk]
    exact multiplication_entry N L A hi hk

#print axioms CyclicInclusion.index_of_computed_radical

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
