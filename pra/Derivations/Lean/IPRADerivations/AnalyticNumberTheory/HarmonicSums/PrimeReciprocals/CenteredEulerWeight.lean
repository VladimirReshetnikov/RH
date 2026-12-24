import IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalCenteredDeterminant
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.FiniteEulerWeight

/-! # A selected prime weight with a bound linear in the cutoff exponent

Take m = 12dL. Only the first column of the initial matrix needs a
bound proportional to m. The other columns are compared with it.
The output is in the cleared form used for comparisons of exponents. -/

set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 7800

namespace LeanProofs.IPRA.AnalyticNumberTheory.PrimeDigitCharge

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations
open DeterminantErrorSchedule (exponent mass)
open GaussianCharacteristicSensitivity (sensitivity)
open GaussianRationalL1 (scalarAbs)
open GeneratedModels (theory)
open HarmonicUpper (localFactor)
open ModelCompleteness (PRAModel)
open NaturalHistogram (count)
open RationalArgmin (rationalLE)
open RationalColumnDifference (gaps determinant_bound)
open RationalEmbeddedLength (column)
open RationalFiniteProduct (adjusted)
open RationalGaussianEmbedding (scalarOne)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open WeightedSelection (base selected weight denominator)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def coefficient (d r Z : PTm n) :=
  two * pw two (d*r) * pw two r * (num 12*d) * pw (r*Z) r

ipra_subst coefficient [pw]

private theorem collect (d r Z L b : PTm n) :
    Γ ⊢[PRAAx] two*pw two (d*r)*pw (two*b) r*(num 12*d*L*pw (r*Z) r) ≐
      coefficient d r Z * L * pw b r := by
  unfold coefficient
  ipra_rw [pw_mul_bases two b]
  ipra_ring

variable {M : PRAModel} {x : M.V}

theorem Family.centered_weight {g q : PTm 2} {N d L : PTm 1}
    (S F W : PTm 2) (J r B C Z : PTm 1)
    (family : Family M x g q N (var 0) (var 0) (pw two L) d)
    (cut : le N J ∈ theory M x) (hd : le d C ∈ theory M x)
    (degree : le one d ∈ theory M x) (size : le one L ∈ theory M x)
    (rank : le one r ∈ theory M x) :
    let y := (var 0 : PTm 1)
    let m := num 12*d*L
    let K := sensitivity r B
    let V := exponent (pw two (d*r)) K C m
    let U := mass C m V
    let D := pw two V
    let X := pw two (m*V)
    (∀ i, lt i J ∈ theory M x → lt (inst2 g i y) X ∈ theory M x) →
    (∀ t, lt t X ∈ theory M x → le (count g J y t) d ∈ theory M x) →
    (∀ i, lt i J ∈ theory M x → localFactor M x (inst2 S i y) (inst2 S (succ i) y)
      (inst2 F i y) r B (succ (succ (inst2 g i y))) U D) →
    (∀ i, lt i N ∈ theory M x → selected M x W i y →
      adjusted (inst2 F i y) (inst2 (base g) i y) (inst2 (scale q m D) i y)
        (inst2 (removed q m D) i y) r ∈ theory M x) →
    column (inst2 S zero y) r zero (m*Z) ∈ theory M x →
    gaps (inst2 S zero y) r r Z ∈ theory M x →
    rationalLE scalarOne (scalarAbs (determinant (inst2 S J y) r)) ∈ theory M x →
    le (pw (weight g W N y) r) (coefficient d r Z * L * pw (denominator g N y) r) ∈ theory M x := by
  intro y m K V U D X fit cap steps chosen first rest last
  have hm : le one m ∈ theory M x := by
    ipra_derive [degree,size]
    exact Common.one_le_mul _ _ (Common.one_le_mul _ _ (by ipra_le 11) degree) size
  have high := ipra_fact [rank,hm,first,rest] => determinant_bound rank hm first rest
  have total := Family.euler_weight S F W J r B m C (m*pw (r*Z) r) family cut hd hm
    (by ipra_derive []; exact le_refl _) fit cap steps chosen high last
  ipra_derive [total]
  exact le_congr (.eqRefl _) (collect d r Z L _) total

#print axioms Family.centered_weight

end LeanProofs.IPRA.AnalyticNumberTheory.PrimeDigitCharge
