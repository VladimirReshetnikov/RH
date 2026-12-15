import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaThreeGridTest
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaCorrectionMap

/-! # Test the corrected univariate series in the original algebra at three

Both the slope coefficients and the curve come from the base.
The two parameters used for adjoining the fifth root disappear
from the divisibility hypothesis. -/

set_option autoImplicit false
set_option maxHeartbeats 4970000
set_option maxRecDepth 8000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.Algebra.FiniteAlgebra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.PTm (num)
open LeanProofs.IPRA.Foundations.NumeralPrimes (prime_num)
open TerminalJetExponential (inertDegree)
open ModularArithmetic (primePowerInverse frameInverse)
open MinorSubst (volume degreeWord)
open LeanProofs.IPRA.Analysis.RationalQuadraticExponential (series)
open LeanProofs.IPRA.Algebra.DividedPowers
open TableRing
open LeanProofs.IPRA.Analysis.RationalPolynomialPrimeIntegral (coefficients)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def threeBaseTest (d S : PTm n) :=
  let p : PTm n := num 3
  let k := d+d
  let q := pw p k
  let D := inertDegree p
  let R := weightedRoot q p (pred q * primePowerInverse p k two)
  let X := MonicBasis.basis q D one
  correctedSeries slopeProgram p k D R S X d (threeBaseCurve k S d) (threeCoefficients d S zero).1

theorem three_base_test (d S s t : PTm n) (hd : Γ ⊢[PRAAx] le one d)
    (div : Γ ⊢[PRAAx] indexDivisible (num 3) (inertDegree (num 3)) (succ d) (threeBaseTest d S)) :
    Γ ⊢[PRAAx] indexDivisible (num 3) (two*(two*inertDegree (num 3))) (succ d) (threeGridTest d S s t) := by
  let p : PTm n := num 3
  let k := d+d
  let q := pw p k
  let D := inertDegree p
  let F := two*(two*D)
  let u := pred q * primePowerInverse p k two
  let R := weightedRoot q p u
  let T := quarticRelation q p D s u
  let X := MonicBasis.basis q D one
  let x := quarticData q p D s t u
  have hp : Γ ⊢[PRAAx] Primes.prime p := prime_num 3 1 (by decide) (by decide) (by decide)
  obtain ⟨hq,_⟩ := three_trace_inputs k s t (le_trans hd (le_add_left d d))
  have pos := le_trans Common.one_le_two hq
  have maps := quartic_split_linear q p D S s t u hq inert_three_width
  refine index_divisible_map quarticEmbedding p k D F x d (threeBaseTest d S) _ hp (le_add_left d d)
    maps.andE₂.andE₂ (jet_scale_one_product _ _ _ _ _ _ _ pos) ?_ div
  exact jet_map_corrected_series quarticEmbedding slopeProgram p k D R S F T t x X
    (quarticParameter q p D s t u) d (threeBaseCurve k S d) (threeCoefficients d S zero).1
    pos maps.andE₁.andE₂.andE₂.andE₁ maps.andE₂.andE₂ (quartic_generator q p D s t u hq inert_three_width)

open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalModelGuard (theory maximal)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item)
open LeanProofs.IPRA.Analysis
open RationalPolynomialPrimeIntegral (coefficients)
open RationalGaussianEmbedding (scalarZero)
open RationalNaturalFractions (unitWeight)

variable {M : PRAModel} {x : M.V}

theorem three_source_of_base_test (v : FamilyNetwork 1) (b d S A j : PTm 1) (G : PTm 2)
    (hd : le one d ∈ theory M x)
    (div : indexDivisible (num 3) (inertDegree (num 3)) (succ d) (threeBaseTest d S) ∈
      theory M x) :
    let p : PTm 1 := num 3
    let r : PTm 1 := num 5*(one*one)
    let z := threeNetwork v
    let L := volume z.Q b z.m
    let word := fun e => degreeWord d L e d ∈ theory M x
    let raw := fun e => wordPowerRead d L (rationalWordTable d L A) (threeGridTable v b d) r e d
    coefficients p A (Algebra.FiniteSeries.wordBlock d L) ∈ theory M x →
    (∀ e, word e → ((d ≐ num 4*j ⋏ inst2 G e (var 0) ≐ unitWeight (raw e) (pw (num 28) j)) ⋎
      (raw e ≐ scalarZero ⋏ inst2 G e (var 0) ≐ scalarZero)) ∈ theory M x) →
    threeSource v (theory M x) b d G := by
  intro p r z L word raw ha value
  have ctx := prepend hd (prepend div (by simp [Uses] : Uses (theory M x) []))
  have hit := close (maximal M x) ctx (three_base_test d S zero zero (item ctx 0) (item ctx 1))
  exact three_source_of_test v b d S zero zero A j G hd hit ha value

#print axioms three_base_test
#print axioms three_source_of_base_test

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
