import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaThreeFixedProduct
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaCommonSource
import IPRADerivations.Algebra.FiniteSeries.RescaleDilation
import IPRADerivations.Algebra.FiniteSeries.PrimePowerUnscale

/-! # The complete common source at three in degrees divisible by four

Use the precision 2d, the network's number of forms and the common
multiplicity of the factor computation. The remaining table C receives
the same change of variable as the factors before dilation by three. -/

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra.DividedPowers
open TableRing
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.Analysis.RationalQuadraticExponential (series)
open LeanProofs.IPRA.PTm (num)
open LeanProofs.IPRA.Foundations.NumeralPrimes (prime_num num_le not_dvd_num)
open TerminalJetExponential (inertDegree)
open ModularArithmetic (primePowerInverse)
open MinorSubst (volume degreeWord)
open Coefficients

variable {Γ : List (Fm PTm 1)}

theorem three_fixed_source (l : PTm 2) (v : FamilyNetwork 1) (H c b S d C u x e t j : PTm 1)
    (atThree : v.p = num 3) (hd : Γ ⊢[PRAAx] le one d)
    (forms : Γ ⊢[PRAAx] linearForms l (pw (num 3) (d+d)) (inertDegree (num 3))
      d (volume v.Q b v.m) ((b*v.m)*H) x)
    (w : Γ ⊢[PRAAx] degreeWord d (volume v.Q b v.m) e t) (ht : Γ ⊢[PRAAx] le t d)
    (degree : Γ ⊢[PRAAx] t ≐ num 4*j) :
    let k := d+d
    let L := volume v.Q b v.m
    let m := (b*v.m)*H
    let p : PTm 1 := num 3
    let q := pw p k
    let D := inertDegree p
    let R := weightedRoot q p (pred q * primePowerInverse p k two)
    let X := MonicBasis.basis q D one
    let y := primePowerInverse p k (num 32)
    let a := septicThreeCoefficient q D R S X y k
    let K := septicThreeRadical q D R S y k
    let V := septicThreeWeight q D R S K k
    let z := septicThreeFourth q D R S y k
    let Y := series p d (integerTheta 56 septicLinear d) (pairT (num 6) zero)
    let N := wordLength d L
    let U := curveProgram l p k D R S X d L a V x
    let P := commonSource U v H c b D d R S C u (var 0)
    let Q := formProduct l q D R S d L m x (scaledRationalSeries p k D R S X d Y)
    let W := wordRescale q D R S d L z (wordTable d L q D C)
    let i := LeanProofs.IPRA.Algebra.FiniteSeries.wordIndex d L e t
    let T := jetMul q D R S N (wordDilation q D d L p W) (jetPower q D R S N Q (c*(u*u)))
    (Γ ⊢[PRAAx] coeffScale q D (pw (num 28) j) (entry P i) ≐ entry T i) ∧
    (Γ ⊢[PRAAx] entry P i ≐ coeffScale q D (primePowerInverse p k (pw (num 28) j)) (entry T i)) := by
  intro k L m p q D R X y a K V z Y N U P Q W i T
  have hk : Γ ⊢[PRAAx] le one k := le_trans hd (le_add_left d d)
  have hp : Γ ⊢[PRAAx] Primes.prime p := prime_num 3 1 (by decide) (by decide) (by decide)
  let hq := le_trans (num_le (a := 2) (b := 3) (by decide)) (le_base_pw hk)
  let hD := le_trans Common.one_le_two (inert_three_width (Γ := Γ) (n := 1))
  let hR := weighted_root_lt q p D (pred q * primePowerInverse p k two) (le_trans Common.one_le_two hq) hD
  let ctx : TableContext Γ := ⟨q,D,R,S,one,hq,hD,hR⟩
  have hz : Γ ⊢[PRAAx] coeffPower q D R S z (num 4) ≐ coeffScale q D (num 28) (coeffUnit q D R S) := by
    exact constant_power_natural ctx z 4 28 (le_refl one) (septic_three_scale ctx k rfl hk).1
  have prod := curve_program_product l p k D R S X d L a V m x hp hq hD hR forms
  have read := rescale_dilated_forms_degree l q D R S d L z m x _ _ (c*(u*u)) p C _ _ e t j
    hq hD hR forms (three_fixed_series k S d hk) hz w ht degree
  have scaled : Γ ⊢[PRAAx] coeffScale q D (pw (num 28) j) (entry P i) ≐ entry T i := by
    unfold P commonSource
    rw [atThree]
    refine Prf.eqTrans ?_ read
    exact scalar_right_congr _ _ _ (entry_congr (jet_mul_congr _ _ _ _ _ (.eqRefl _)
      (jet_power_congr _ _ _ _ _ prod (.eqRefl _))) (.eqRefl i))
  have hb : Γ ⊢[PRAAx] neg (dvd p (num 28)) :=
    .impI (not_dvd_num 28 3 (by decide) (by decide) (.eqRefl (num 3)) .hyp0)
  refine ⟨scaled,unscale_prime_power_entry p k D R S N (num 28) j P i (entry T i) hp hk hb ?_
    (word_index_lt d L e t w ht) scaled⟩
  unfold P commonSource
  rw [atThree]
  exact jet_unit_mul_power _ _ _ _ _ _ _ _ hq hD hR

#print axioms three_fixed_source

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
