import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaThreeFixedSeries
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaCurveProductRescale
import IPRADerivations.Algebra.FiniteSeries.RescaleScalarDegree

/-! # The fixed rational table in the product of the actual curves at three

In degree 4j the change of variables contributes the scalar 28^j.
The identity uses one copy of this scalar for the whole coefficient,
independently of how its degree is distributed among the factors. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra.DividedPowers
open TableRing
open LeanProofs.IPRA.Foundations.KroneckerDegrees (word)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.Analysis.RationalQuadraticExponential (series)
open LeanProofs.IPRA.PTm (num)
open LeanProofs.IPRA.Foundations.NumeralPrimes (prime_num num_le)
open TerminalJetExponential (inertDegree)
open ModularArithmetic (primePowerInverse)
open Coefficients

variable {Γ : List (Fm PTm 1)}

theorem three_fixed_product (l : PTm 2) (k S d L m x r e t j : PTm 1)
    (hk : Γ ⊢[PRAAx] le one k)
    (forms : Γ ⊢[PRAAx] linearForms l (pw (num 3) k) (inertDegree (num 3)) d L m x)
    (w : Γ ⊢[PRAAx] word d L e t) (ht : Γ ⊢[PRAAx] le t d)
    (degree : Γ ⊢[PRAAx] t ≐ num 4*j) :
    let p : PTm 1 := num 3
    let q := pw p k
    let D := inertDegree p
    let R := weightedRoot q p (pred q * primePowerInverse p k two)
    let X := MonicBasis.basis q D one
    let b := primePowerInverse p k (num 32)
    let a := septicThreeCoefficient q D R S X b k
    let K := septicThreeRadical q D R S b k
    let V := septicThreeWeight q D R S K k
    let Y := series p d (integerTheta 56 septicLinear d) (pairT (num 6) zero)
    let N := wordLength d L
    let U := curveProgram l p k D R S X d L a V x
    let P := jetProduct U q D R S N m (var 0)
    let Q := formProduct l q D R S d L m x (scaledRationalSeries p k D R S X d Y)
    let i := LeanProofs.IPRA.Algebra.FiniteSeries.wordIndex d L e t
    Γ ⊢[PRAAx] coeffScale q D (pw (num 28) j) (entry (jetPower q D R S N P r) i) ≐
      entry (jetPower q D R S N Q r) i := by
  intro p q D R X b a K V Y N U P Q i
  let z := septicThreeFourth q D R S b k
  have hp : Γ ⊢[PRAAx] Primes.prime p := prime_num 3 1 (by decide) (by decide) (by decide)
  let hq := le_trans (num_le (a := 2) (b := 3) (by decide)) (le_base_pw hk)
  let hD := le_trans Common.one_le_two (inert_three_width (Γ := Γ) (n := 1))
  let hR := weighted_root_lt q p D (pred q * primePowerInverse p k two) (le_trans Common.one_le_two hq) hD
  let c : TableContext Γ := ⟨q,D,R,S,one,hq,hD,hR⟩
  have hz : Γ ⊢[PRAAx] coeffPower q D R S z (num 4) ≐ coeffScale q D (num 28) (coeffUnit q D R S) := by
    refine constant_power_exact c z _ 4 (le_refl one) (scalar_unit_fixed _ _ _ _ _ hq hD hR) ?_
    change constantTable c z ^ 4 = tableScalar c (num 28)
    rw [table_scalar_num]
    exact (septic_three_scale c k rfl hk).1
  have prod := curve_product_rescale l p k D R S X d L a V m x z _ r hp hq hD hR forms
    (three_fixed_series k S d hk)
  exact (rescale_scalar_degree q D R S d L z (num 4) (num 28) P r e t j hq hD hR hz w ht degree).eqSymm.eqTrans
    (entry_congr prod (.eqRefl i))

#print axioms three_fixed_product

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
