import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaThreeGridExtension
import IPRADerivations.Algebra.FiniteSeries.LinearWordRescale

/-! # Compute the prefactor in the extension at three

The exponential comes from the base. Linearity over the base thus
allows an arbitrary prefactor in the larger algebra. Project its raw
word table to obtain a single base prefactor for all coefficients. -/

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.PTm (num)
open TerminalJetExponential (inertDegree)
open ModularArithmetic (primePowerInverse frameInverse)
open MinorSubst (volume)
open LeanProofs.IPRA.Algebra.DividedPowers
open TableRing

variable {n : ℕ} {Γ : List (Fm PTm n)}

def threeGridExpansion (v : FamilyNetwork n) (b d S s t W : PTm n) :=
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
  let C := wordTable d L q F W
  wordRescale q F T t d L (inst2 quarticEmbedding Z x)
    (extendedSource p d L F T t X C (threeGridSum v b d S s t))

theorem three_grid_prefactor (v : FamilyNetwork n) (b d S s t W : PTm n)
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
    let U := jetMap quarticRetraction (Algebra.FiniteSeries.wordBlock d L) y W
    let P := sourceJet z b d D R S U (threeExponent v b d S)
    Γ ⊢[PRAAx] jetMap quarticRetraction (wordLength d L) y (threeGridExpansion v b d S s t W) ≐
      wordRescale q D R S d L Z P := by
  intro p k q D z L u R Z y U P
  let F := two*(two*D)
  let T := quarticRelation q p D s u
  let x := quarticData q p D s t u
  let N := wordLength d L
  let X := MonicBasis.basis q D one
  let E := jetExponential p k D R S X d N (threeExponent v b d S) (quo d two)
  obtain ⟨hq,hF,_⟩ := three_trace_inputs k s t (le_trans hd (le_add_left d d))
  have hD : Γ ⊢[PRAAx] le two D := inert_three_width
  have pos := le_trans Common.one_le_two hq
  have maps := quartic_split_linear q p D S s t u hq hD
  have hom := maps.andE₁.andE₂.andE₂.andE₁
  refine jet_linear_rescaled_product quarticEmbedding quarticRetraction q D R S F T t x y
    d L Z W E _ pos (le_trans Common.one_le_two hD) hF hom maps.andE₂.andE₁ ?_
  refine (jet_map_exponential quarticEmbedding p k D R S F T t x X d N _ _ pos hom).eqTrans ?_
  ipra_rw [quartic_generator q p D s t u hq hD,three_grid_sum v b d S s t hd] using [subst_jetExponential]

#print axioms three_grid_prefactor

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
