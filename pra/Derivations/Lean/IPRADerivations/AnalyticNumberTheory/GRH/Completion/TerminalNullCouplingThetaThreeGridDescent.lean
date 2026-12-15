import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaThreeGridPower
import IPRADerivations.Algebra.FiniteSeries.RationalRootDescent

/-! # Return the entire grid product to the base algebra at three

Apply the two projections after forming the product in the extension.
Every word agrees with the same rational read used upstairs. -/

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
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

def threeGridPowerTable (v : FamilyNetwork n) (b d s t A r : PTm n) :=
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
  let Y := series p d (integerTheta 56 septicLinear d) (pairT (num 6) zero)
  let E := scaledRationalSeries p k F T t X d Y
  let B := matrixProduct q F T t d L ((b*z.m)*H) M E
  let C := integralWordTable p k F T t X d L A
  let W := wordDilation q F d L p (wordTable d L q F C)
  let N := wordLength d L
  jetMul q F T t N W (jetPower q F T t N B r)

def threeGridProduct (v : FamilyNetwork n) (b d S s t A r : PTm n) :=
  let p : PTm n := num 3
  let k := d+d
  let q := pw p k
  let D := inertDegree p
  let z := threeNetwork v
  let L := volume z.Q b z.m
  let u := pred q * primePowerInverse p k two
  jetMap quarticRetraction (wordLength d L) (quarticReturn q p D S s u)
    (threeGridPowerTable v b d s t A r)

theorem three_grid_descent (v : FamilyNetwork n) (b d S s t A r e j : PTm n)
    (hd : Γ ⊢[PRAAx] le one d) (hr : Γ ⊢[PRAAx] le one r)
    (w : Γ ⊢[PRAAx] degreeWord d (volume (threeNetwork v).Q b (threeNetwork v).m) e j)
    (hj : Γ ⊢[PRAAx] le j d) :
    let p : PTm n := num 3
    let k := d+d
    let q := pw p k
    let D := inertDegree p
    let z := threeNetwork v
    let L := volume z.Q b z.m
    let u := pred q * primePowerInverse p k two
    let R := weightedRoot q p u
    let X := MonicBasis.basis q D one
    let value := wordPowerRead d L (rationalWordTable d L A) (threeGridTable v b d) r e j
    (Γ ⊢[PRAAx] coefficients p A (Algebra.FiniteSeries.wordBlock d L)) →
    (Γ ⊢[PRAAx] scaledEntry p k D R S X j value
      (entry (threeGridProduct v b d S s t A r) (Algebra.FiniteSeries.wordIndex d L e j))) := by
  intro p k q D z L u R X value ha
  have hp : Γ ⊢[PRAAx] Primes.prime p := prime_num 3 1 (by decide) (by decide) (by decide)
  have hq := le_trans hp.andE₁ (le_base_pw (le_trans hd (le_add_left d d)))
  have hD : Γ ⊢[PRAAx] le two D := inert_three_width
  have maps := quartic_split_linear q p D S s t u hq hD
  have split := maps.andE₁.andE₂.andE₂
  refine scaled_entry_congr (.eqRefl _) (jet_map_at _ _ _ _ _ (word_index_lt _ _ _ _ w hj)) ?_
  exact scaled_entry_retract quarticEmbedding quarticRetraction p k D R S X _ _ _ _ _ _ j value _
    (le_trans Common.one_le_two hq) split.andE₁ maps.andE₂.andE₂ split.andE₂.andE₁
    (quartic_generator q p D s t u hq hD) (three_grid_power v b d s t A r e j hd hr w hj ha)

#print axioms three_grid_descent

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
