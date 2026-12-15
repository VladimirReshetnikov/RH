import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaThreeFixedSource
import IPRADerivations.Algebra.FiniteSeries.MatrixPrograms

/-! # The top matrix coefficient at three

Compute the read in the matrix jet for every row matrix. Only the
fixed derivative table, the residual word table and their evaluation
parameters enter the replacement. The curve recurrence has disappeared
from this side of the comparison. -/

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
open Coefficients

variable {Γ : List (Fm PTm 1)}

def threeMatrixValue (H c m S d L C u M e j : PTm 1) :=
  let k := d+d
  let p : PTm 1 := num 3
  let q := pw p k
  let D := inertDegree p
  let R := weightedRoot q p (pred q * primePowerInverse p k two)
  let X := MonicBasis.basis q D one
  let z := septicThreeFourth q D R S (primePowerInverse p k (num 32)) k
  let l := matrixProgram q D R S d L M
  let Y := series p d (integerTheta 56 septicLinear d) (pairT (num 6) zero)
  let Q := formProduct l q D R S d L (m*H) (var 0) (scaledRationalSeries p k D R S X d Y)
  let W := wordRescale q D R S d L z (wordTable d L q D C)
  let N := wordLength d L
  let T := jetMul q D R S N (wordDilation q D d L p W) (jetPower q D R S N Q (c*(u*u)))
  let i := LeanProofs.IPRA.Algebra.FiniteSeries.wordIndex d L e d
  coeffScale q D (primePowerInverse p k (pw (num 28) j)) (entry T i)

theorem three_matrix_entry (v : FamilyNetwork 1) (H c b S d C u M e j : PTm 1)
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
    let P := commonSource U v H c b D d R S C u (var 0)
    let i := LeanProofs.IPRA.Algebra.FiniteSeries.wordIndex d L e d
    Γ ⊢[PRAAx] entry P i ≐ threeMatrixValue H c (b*v.m) S d L C u M e j := by
  intro k L p q D R X y a K V l U P i
  exact (three_fixed_source l v H c b S d C u (var 0) e d j atThree hd
    (matrix_linear_forms q D R S d L M _) w (le_refl d) degree).2

#print axioms three_matrix_entry

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
