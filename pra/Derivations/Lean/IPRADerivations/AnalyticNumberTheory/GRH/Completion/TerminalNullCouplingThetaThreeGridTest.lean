import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaThreeGridReduction
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaCorrectionFactors

/-! # One divisibility test at three, independent of the network and copy count -/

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

def threeGridTest (d S s t : PTm n) :=
  let p : PTm n := num 3
  let k := d+d
  let q := pw p k
  let D := inertDegree p
  let F := two*(two*D)
  let u := pred q * primePowerInverse p k two
  let T := quarticRelation q p D s u
  let X := quarticParameter q p D s t u
  let x := quarticData q p D s t u
  let c := (threeCoefficients d S s).1
  correctedSeries threeProgram p k F T t X d (threeGridCurve k S s t d) (pairT c x)

def threeGridQuotients (v : FamilyNetwork n) (b d S s t : PTm n) :=
  let p : PTm n := num 3
  let H : PTm n := num 5
  let k := d+d
  let q := pw p k
  let D := inertDegree p
  let F := two*(two*D)
  let z := threeNetwork v
  let L := volume z.Q b z.m
  let K := ReducedResidues.labels H
  let u := pred q * primePowerInverse p k two
  let T := quarticRelation q p D s u
  let Z := quarticFifth q p D k s t
  let M := fourierForms q F T t Z H z.Q b z.m K (frameInverse p H one)
  tripleData q F T t d L M (pairT p (threeGridTest d S s t))

theorem three_grid_test (v : FamilyNetwork n) (b d S s t : PTm n)
    (hd : Γ ⊢[PRAAx] le one d)
    (div : Γ ⊢[PRAAx] indexDivisible (num 3) (two*(two*inertDegree (num 3))) (succ d)
      (threeGridTest d S s t)) :
    Γ ⊢[PRAAx] threeGridFactors matrixQuotientBody v b d S s t (threeGridQuotients v b d S s t) := by
  let p : PTm n := num 3
  let H : PTm n := num 5
  let k := d+d
  let q := pw p k
  let D := inertDegree p
  let F := two*(two*D)
  let z := threeNetwork v
  let L := volume z.Q b z.m
  let K := ReducedResidues.labels H
  let u := pred q * primePowerInverse p k two
  let T := quarticRelation q p D s u
  let X := quarticParameter q p D s t u
  let Z := quarticFifth q p D k s t
  let M := fourierForms q F T t Z H z.Q b z.m K (frameInverse p H one)
  let x := quarticData q p D s t u
  let R := weightedRoot q p u
  let c := (threeCoefficients d S s).1
  have hp : Γ ⊢[PRAAx] Primes.prime p := prime_num 3 1 (by decide) (by decide) (by decide)
  obtain ⟨hq,hF,hT,_⟩ := three_trace_inputs k s t (le_trans hd (le_add_left d d))
  have maps := quartic_split_linear q p D S s t u hq inert_three_width
  have low : Γ ⊢[PRAAx] correctionOrder slopeProgram q D c := slope_program_order _ _ _ _ _ _ _ _
  have ord := correction_chain slopeProgram quarticEmbedding q D R S F T t c x low maps.andE₁.andE₂.andE₂.andE₁
  exact correction_factors threeProgram p k F T t X d L (threeGridCurve k S s t d) (pairT c x)
    M ((b*z.m)*H) hp (le_add_left d d) hq hF hT ord div

open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.PTm (num)
open TerminalModelGuard (theory maximal)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item)
open LeanProofs.IPRA.Analysis
open RationalPolynomialPrimeIntegral (coefficients)
open RationalGaussianEmbedding (scalarZero)
open RationalNaturalFractions (unitWeight)

variable {M : PRAModel} {x : M.V}

theorem three_source_of_test (v : FamilyNetwork 1) (b d S s t A j : PTm 1) (G : PTm 2)
    (hd : le one d ∈ theory M x)
    (div : indexDivisible (num 3) (two*(two*inertDegree (num 3))) (succ d) (threeGridTest d S s t) ∈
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
  have facts := close (maximal M x) ctx (three_grid_test v b d S s t (item ctx 0) (item ctx 1))
  exact three_source_of_factors matrixQuotientBody v b d S s t A (threeGridQuotients v b d S s t)
    j G hd facts ha value

#print axioms three_grid_test
#print axioms three_source_of_test

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
