import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaThreeExponent
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaNetworkLift
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaJetTotal
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaEvaluateQuadratic
import IPRADerivations.Algebra.FiniteSeries.QuadraticMap
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaThreeOrbit
import IPRADerivations.Algebra.FiniteSeries.RetractWordRescale

/-! # Lift the computed exponent and the full rescaled source at three

Use the same Fourier matrix as the grid product. The sum of the slope
corrections is the image of the computed base exponent. Projecting the
rescaled exponential product recovers the rescaled source. -/

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.PTm (num)
open LeanProofs.IPRA.Foundations.NumeralPrimes (prime_num)
open TerminalJetExponential (inertDegree)
open ModularArithmetic (primePowerInverse frameInverse)
open MinorSubst (volume)
open LeanProofs.IPRA.Algebra.DividedPowers
open TableRing

variable {n : ℕ} {Γ : List (Fm PTm n)}

def threeGridSum (v : FamilyNetwork n) (b d S s t : PTm n) :=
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
  let x := quarticData q p D s t u
  let C := (threeCoefficients d S s).1
  let W := fourierWeights H b z.m (H*(one*one))
  weightedSum (matrixTaylorBody threeProgram) q F (wordLength d L) ((b*z.m)*H) W
    (tripleData q F T t d L M (pairT C x))

theorem three_grid_sum (v : FamilyNetwork n) (b d S s t : PTm n)
    (hd : Γ ⊢[PRAAx] le one d) :
    let p : PTm n := num 3
    let k := d+d
    let q := pw p k
    let D := inertDegree p
    let z := threeNetwork v
    let N := wordLength d (volume z.Q b z.m)
    let u := pred q * primePowerInverse p k two
    let x := quarticData q p D s t u
    Γ ⊢[PRAAx] jetMap quarticEmbedding N x (threeExponent v b d S) ≐ threeGridSum v b d S s t := by
  intro p k q D z N u x
  let H : PTm n := num 5
  let F := two*(two*D)
  let K := ReducedResidues.labels H
  obtain ⟨hq,hF,hT,hm,hz,_⟩ := three_trace_inputs k s t (le_trans hd (le_add_left d d))
  have maps := quartic_split_linear q p D S s t u hq inert_three_width
  have fit : Γ ⊢[PRAAx] le (volume z.Q b z.m) (z.Q*(b*z.m)) :=
    le_congr (mul_assoc _ _ _).eqSymm (.eqRefl _) (le_refl _)
  exact cyclic_weighted quarticEmbedding slopeProgram q D (weightedRoot q p u) S
    F (quarticRelation q p D s u) t (quarticFifth q p D k s t) d (volume z.Q b z.m) z.Q H K
    (frameInverse p H one) (b*z.m) (H*(one*one)) x (threeCoefficients d S s).1
    hq hF hT hm.andE₁ fit hz maps.andE₁.andE₂.andE₂.andE₁ maps.andE₂.andE₂

def threeGridExtension (v : FamilyNetwork n) (b d S s t W : PTm n) :=
  let p : PTm n := num 3
  let k := d+d
  let q := pw p k
  let D := inertDegree p
  let F := two*(two*D)
  let z := threeNetwork v
  let L := volume z.Q b z.m
  let u := pred q * primePowerInverse p k two
  let R := weightedRoot q p u
  let T := quarticRelation q p D s u
  let X := quarticParameter q p D s t u
  let Z := septicThreeFourth q D R S (primePowerInverse p k (num 32)) k
  let x := quarticData q p D s t u
  let C := jetMap quarticEmbedding (wordLength d L) x (wordTable d L q D W)
  wordRescale q F T t d L (inst2 quarticEmbedding Z x)
    (extendedSource p d L F T t X C (threeGridSum v b d S s t))

theorem three_grid_extension (v : FamilyNetwork n) (b d S s t W : PTm n)
    (hd : Γ ⊢[PRAAx] le one d) :
    let p : PTm n := num 3
    let k := d+d
    let q := pw p k
    let D := inertDegree p
    let z := threeNetwork v
    let L := volume z.Q b z.m
    let u := pred q * primePowerInverse p k two
    let R := weightedRoot q p u
    let Z := septicThreeFourth q D R S (primePowerInverse p k (num 32)) k
    let y := quarticReturn q p D S s u
    let P := sourceJet z b d D R S W (threeExponent v b d S)
    Γ ⊢[PRAAx] jetMap quarticRetraction (wordLength d L) y (threeGridExtension v b d S s t W) ≐
      wordRescale q D R S d L Z P := by
  intro p k q D z L u R Z y P
  let F := two*(two*D)
  let T := quarticRelation q p D s u
  let x := quarticData q p D s t u
  have hp : Γ ⊢[PRAAx] Primes.prime p := prime_num 3 1 (by decide) (by decide) (by decide)
  have hq := le_trans hp.andE₁ (le_base_pw (le_trans hd (le_add_left d d)))
  have pos := le_trans Common.one_le_two hq
  have maps := (quartic_split_linear q p D S s t u hq inert_three_width).andE₁.andE₂.andE₂
  refine retract_word_rescale quarticEmbedding quarticRetraction q D R S F T t x y d L Z P _
    pos maps.andE₁ maps.andE₂.andE₁ ?_
  refine (jet_map_source quarticEmbedding p d L D R S F T t x (MonicBasis.basis q D one)
    (wordTable d L q D W) _ _ pos maps.andE₁
    (three_grid_sum v b d S s t hd)).eqTrans ?_
  refine jet_mul_congr _ _ _ _ _ (.eqRefl _) ?_
  ipra_rw [quartic_generator q p D s t u hq inert_three_width] using [subst_jetExponential]

#print axioms three_grid_sum
#print axioms three_grid_extension

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
