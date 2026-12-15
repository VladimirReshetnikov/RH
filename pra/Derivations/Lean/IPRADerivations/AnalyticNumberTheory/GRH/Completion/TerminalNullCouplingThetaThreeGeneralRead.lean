import IPRADerivations.Algebra.FiniteSeries.RationalRescale
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaThreeWordRead

/-! # The matrix read at three in every positive degree

Keep the inverse fourth root in the coefficient algebra. This identifies
the original coefficient without a congruence condition on the degree
and without dividing a rational coefficient by a fractional power. -/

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
open LeanProofs.IPRA.Foundations.NumeralPrimes (prime_num)
open Primes (prime)
open Coefficients

variable {Γ : List (Fm PTm 1)}

theorem three_general_read (v : FamilyNetwork 1) (H c b S d C u M e A B : PTm 1)
    (atThree : v.p = num 3) (hd : Γ ⊢[PRAAx] le one d)
    (w : Γ ⊢[PRAAx] degreeWord d (volume v.Q b v.m) e d)
    (hr : Γ ⊢[PRAAx] le one (c*(u*u))) :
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
    let Y := series p d (integerTheta 56 septicLinear d) (pairT (num 6) zero)
    let Q := formProduct l q D R S d L (b*v.m*H) (var 0) (scaledRationalSeries p k D R S X d Y)
    let W := wordDilation q D d L p (wordTable d L q D C)
    (Γ ⊢[PRAAx] scaledWords p k D R S X d L A W) →
    (Γ ⊢[PRAAx] scaledWords p k D R S X d L B Q) →
    let w := septicThreeInverse k D R S
    (Γ ⊢[PRAAx] scaledEntry p k D R S (coeffMul q D R S w X) d
      (wordPowerRead d L A B (c*(u*u)) e d) (entry P i)) := by
  intro k L p q D R X y a K V l U P i Y Q W ha hb inv
  have hp : Γ ⊢[PRAAx] prime p := prime_num 3 1 (by decide) (by decide) (by decide)
  have hk : Γ ⊢[PRAAx] le one k := le_trans hd (le_add_left d d)
  have hq := le_trans hp.andE₁ (le_base_pw hk)
  have hD := le_trans Common.one_le_two (inert_three_width (Γ := Γ) (n := 1))
  have hR := weighted_root_lt q p D (pred q * primePowerInverse p k two) (le_trans Common.one_le_two hq) hD
  have h := scaled_word_power_read p k D R S X d L A B W Q (c*(u*u)) e d hp hq hD hR ha hb hr w (le_refl d)
  let z := septicThreeFourth q D R S y k
  let N := wordLength d L
  let r := c*(u*u)
  let m := b*v.m*H
  let C' := threeSourceTable S d L C
  have hz := septic_three_inverse k D R S hk hD hR
  refine scaled_entry_preimage p k D R S X d L z inv P
    (jetMul q D R S N W (jetPower q D R S N Q r)) e d _ hq hD hR w (le_refl d) hz ?_ ?_ h
  · unfold P commonSource
    rw [atThree]
    exact jet_unit_mul_power _ _ _ _ _ _ _ _ hq hD hR
  have forms := matrix_linear_forms (Δ := Γ) q D R S d L M m
  have prod := curve_program_product l p k D R S X d L a V m (var 0) hp hq hD hR forms
  have read := rescale_dilated_forms l q D R S d L z m (var 0) _ _ r p C'
    hq hD hR forms (three_fixed_series k S d hk)
  have lifted := word_preimage_dilated_power q D R S d L z inv (wordTable d L q D C) p Q r
    hq hD hR hz (word_table_support _ _ _ _ C)
  unfold P commonSource
  rw [atThree]
  refine Prf.eqTrans ?_ (read.eqTrans lifted)
  exact word_rescale_congr _ _ _ _ _ _ (.eqRefl _) (jet_mul_congr _ _ _ _ _ (.eqRefl _)
    (jet_power_congr _ _ _ _ _ prod (.eqRefl _)))

#print axioms three_general_read

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
