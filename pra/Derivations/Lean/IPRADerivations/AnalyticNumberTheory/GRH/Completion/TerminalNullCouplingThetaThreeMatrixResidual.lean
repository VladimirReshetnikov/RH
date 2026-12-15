import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaThreeMatrixEntry
import IPRADerivations.Algebra.FiniteSeries.RescalePreimage
import IPRADerivations.Algebra.DividedPowers.SepticThreeInverse

/-! # Prescribing the residual table of the rational calculation at three

One choice of the source table realizes all the requested reads at
once. It depends on the word layout, precision and desired coefficients,
independently of the matrix, the multiplicity and the selected word. -/

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra.DividedPowers
open TableRing
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Analysis.RationalQuadraticExponential (series)
open LeanProofs.IPRA.PTm (num)
open TerminalJetExponential (inertDegree)
open ModularArithmetic (primePowerInverse)
open MinorSubst (volume degreeWord)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.Foundations.NumeralPrimes (num_le)
open Coefficients

variable {Γ : List (Fm PTm 1)}

def threeSourceTable (S d L C : PTm 1) :=
  let k := d+d
  let p : PTm 1 := num 3
  let q := pw p k
  let D := inertDegree p
  let R := weightedRoot q p (pred q * primePowerInverse p k two)
  wordPreimage q D R S d L (septicThreeInverse k D R S) (wordTable d L q D C)

def threeRationalValue (H c m S d L C u M e j : PTm 1) :=
  let k := d+d
  let p : PTm 1 := num 3
  let q := pw p k
  let D := inertDegree p
  let R := weightedRoot q p (pred q * primePowerInverse p k two)
  let X := MonicBasis.basis q D one
  let l := matrixProgram q D R S d L M
  let Y := series p d (integerTheta 56 septicLinear d) (pairT (num 6) zero)
  let Q := formProduct l q D R S d L (m*H) (var 0) (scaledRationalSeries p k D R S X d Y)
  let W := wordTable d L q D C
  let N := wordLength d L
  let T := jetMul q D R S N (wordDilation q D d L p W) (jetPower q D R S N Q (c*(u*u)))
  let i := LeanProofs.IPRA.Algebra.FiniteSeries.wordIndex d L e d
  coeffScale q D (primePowerInverse p k (pw (num 28) j)) (entry T i)

theorem three_matrix_residual (H c m S d L C u M e j : PTm 1)
    (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] threeMatrixValue H c m S d L (threeSourceTable S d L C) u M e j ≐
      threeRationalValue H c m S d L C u M e j := by
  let k := d+d
  let p : PTm 1 := num 3
  let q := pw p k
  let D := inertDegree p
  let R := weightedRoot q p (pred q * primePowerInverse p k two)
  have hk : Γ ⊢[PRAAx] le one k := le_trans hd (le_add_left d d)
  let hq := le_trans (num_le (a := 2) (b := 3) (by decide)) (le_base_pw hk)
  let hD := le_trans Common.one_le_two (inert_three_width (Γ := Γ) (n := 1))
  let hR := weighted_root_lt q p D (pred q * primePowerInverse p k two) (le_trans Common.one_le_two hq) hD
  refine scalar_right_congr _ _ _ (entry_congr ?_ (.eqRefl _))
  exact word_preimage_dilated_power q D R S d L _ _ _ p _ _ hq hD hR
    (septic_three_inverse k D R S hk hD hR) (word_table_support _ _ _ _ C)

theorem three_rational_entry (v : FamilyNetwork 1) (H c b S d C u M e j : PTm 1)
    (atThree : v.p = num 3) (hd : Γ ⊢[PRAAx] le one d)
    (w : Γ ⊢[PRAAx] degreeWord d (volume v.Q b v.m) e d)
    (degree : Γ ⊢[PRAAx] d ≐ num 4*j) :
    let k := d+d
    let L := volume v.Q b v.m
    let p : PTm 1 := num 3
    let q := pw p k
    let D := inertDegree p
    let R := weightedRoot q p (pred q * primePowerInverse p k two)
    let X := MonicBasis.basis q D one
    let y := primePowerInverse p k (num 32)
    let a := septicThreeCoefficient q D R S X y k
    let K := septicThreeRadical q D R S y k
    let V := septicThreeWeight q D R S K k
    let l := matrixProgram q D R S d L M
    let U := curveProgram l p k D R S X d L a V (var 0)
    let P := commonSource U v H c b D d R S (threeSourceTable S d L C) u (var 0)
    let i := LeanProofs.IPRA.Algebra.FiniteSeries.wordIndex d L e d
    Γ ⊢[PRAAx] entry P i ≐ threeRationalValue H c (b*v.m) S d L C u M e j := by
  intro k L p q D R X y a K V l U P i
  exact (three_matrix_entry v H c b S d (threeSourceTable S d L C) u M e j atThree hd w degree).eqTrans
    (three_matrix_residual H c (b*v.m) S d L C u M e j hd)

#print axioms three_matrix_residual
#print axioms three_rational_entry

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
