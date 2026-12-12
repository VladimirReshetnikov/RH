import IPRADerivations.Analysis.Euler.Integration.GaussianEulerIntegrandName
import IPRADerivations.Analysis.Exponential.Names.Identities.GaussianNamedFiniteExponentialFold
import IPRADerivations.Analysis.Exponential.Names.Evaluators.GaussianExponentialRadiusIndependence
import IPRADerivations.Analysis.Names.FiniteOperations.GaussianNamedFiniteConstantFolds
import IPRADerivations.Analysis.Integration.Quadrature.SquareSubstitution.GaussianRationalQuadratureSquareCells
import IPRADerivations.Analysis.Gamma.Ratios.Wendel.GaussianGammaRationalWendelBoundary
import IPRADerivations.Analysis.Beta.EulerProducts.GaussianEulerBetaPrimitiveEvaluationPascal
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.QSumTactics
import IPRADerivations.Core.InductTactics

/-! On a finite coordinate list with a common positive denominator,
the original radial Gaussian is the named product of the original
one-coordinate decay factors. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSchurGaussianRadialFactor

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianEulerIntegrandName (decayF decayData decayPoint subst_decayPoint)
open GaussianGammaCanonicalExponent (constantF constant_regular)
open GaussianGammaFiniteApproximantName (exponentialInputData exponential_input)
open GaussianGammaWeierstrassApproximant (constant_data_cross)
open GaussianInverseBinomialRows (negative_congr)
open GaussianNameBounds (U)
open GaussianNameEquivalence (crossEquivalent cross_trans cross_symm)
open GaussianNamedFiniteConstantFolds (rows_regular sum_cross)
open GaussianNamedFiniteExponentialFold (exponentialBody exponentialBody_at exponential_product_cross)
open GaussianPositiveRationalLogarithm (fraction)
open GaussianRationalFiniteSum (sum)
open GaussianRationalQuadratureSquareCells (fraction_add_same)
open GaussianRationalSyntheticDivision (qadd_congr)
open QSumTactics (qsum_negative_add)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def base (B x : PTm n) := pairT B x
def exponentBody (f : PTm 2) : PTm 2 :=
  decayPoint (inst2 f (var 0) (sndT (var 1))) (fstT (var 1))
abbrev axisDataBody (f : PTm 2) : PTm 2 := exponentialBody constantF (exponentBody f)
abbrev coordinateProductF (f : PTm 2) := GaussianNamedFiniteExponentialFold.productF constantF (exponentBody f)
def coordinateProductData (f : PTm 2) (N B x : PTm n) :=
  GaussianNamedFiniteExponentialFold.productData constantF (exponentBody f) N (base B x)

ipra_subst base

theorem exponent_at (f : PTm 2) (i B x : PTm n) :
    Γ ⊢[PRAAx] inst2 (exponentBody f) i (base B x) ≐ decayPoint (inst2 f i x) B := by
  have read : inst2 (exponentBody f) i (base B x) = decayPoint
      (inst2 f i (sndT (base B x))) (fstT (base B x)) := by
    simp [inst2,exponentBody,Syn.subst_subst]
    congr 1
    congr 1
    funext j
    fin_cases j <;> simp [subst_sndT]
  rw [read]
  unfold base
  ipra_congr (decayPoint (var 0) (var 1) : PTm 2) with
    [congrInst2 f (.eqRefl i) (snd_pair B x),fst_pair B x]

/-- The factor data at coordinate i are the original Euler decay data. -/
theorem axis_data_at (f : PTm 2) (i B x : PTm n) :
    Γ ⊢[PRAAx] inst2 (axisDataBody f) i (base B x) ≐ decayData (inst2 f i x) B := by
  rw [exponentialBody_at]
  have e := exponent_at (Γ := Γ) f i B x
  change Γ ⊢[PRAAx] exponentialInputData constantF (inst2 (exponentBody f) i (base B x)) ≐
    exponentialInputData constantF (decayPoint (inst2 f i x) B)
  ipra_congr (exponentialInputData constantF (var 0) : PTm 1) with [e] using [exponentialInputData,GaussianNameBounds.subst_U]

private theorem exponent_add (a b B : PTm n) (hB : Γ ⊢[PRAAx] le one B) :
    Γ ⊢[PRAAx] GaussianRationalHorner.qadd (decayPoint a B) (decayPoint b B) ≐ decayPoint (a+b) B :=
  (qsum_negative_add (fraction a B) (fraction b B)).eqSymm.eqTrans
    (negative_congr (fraction_add_same a b B hB))

/-- A single exact fraction is the sum of the finite coordinate exponents. -/
theorem exponent_sum (f : PTm 2) (N B x : PTm n) (hB : Γ ⊢[PRAAx] le one B) :
    Γ ⊢[PRAAx] sum (exponentBody f) N (base B x) ≐ decayPoint (ap2 (sumF f) N x) B := by
  ipra_induct_upto N using [GaussianRationalFiniteSum.subst_sum,subst_base,subst_decayPoint,subst_ap2]
  · have iz := sum_zero (Γ := Γ) f x
    have qz := gaussian_zero B hB
    refine (GaussianRationalFiniteSum.sum_zero _ _).eqTrans (qz.eqSymm.eqTrans ?_)
    ipra_congr (decayPoint (var 0) (var 1) : PTm 2) with [iz.eqSymm,.eqRefl B]
  · let S := Syn.shift B
    let y := Syn.shift x
    let j : PTm (n+1) := var 0
    let prior := sum (exponentBody f) j (base S y) ≐ decayPoint (ap2 (sumF f) j y) S
    let Δ := lt j (Syn.shift N) :: prior :: Γ.map Fm.shift
    have bs : Δ ⊢[PRAAx] le one S := by
      simpa [Δ,S,Fm.shift,Syn.shift,one] using (hB.shift.wk (ψ := prior)).wk (ψ := lt j (Syn.shift N))
    have ih : Δ ⊢[PRAAx] prior := Prf.hyp1
    have step := GaussianRationalFiniteSum.sum_succ (Γ := Δ) (exponentBody f) j (base S y)
    have read := qadd_congr ih (exponent_at f j S y)
    have last : Δ ⊢[PRAAx] decayPoint (ap2 (sumF f) j y+inst2 f j y) S ≐
        decayPoint (ap2 (sumF f) (succ j) y) S := by
      ipra_congr (decayPoint (var 0) (var 1) : PTm 2) with [(sum_succ' f j y).eqSymm,.eqRefl S]
    have final := step.eqTrans (read.eqTrans ((exponent_add _ _ S bs).eqTrans last))
    simpa only [Δ,prior,S,y,j,Syn.shift,subst_base] using final
where
  gaussian_zero (B : PTm n) (hB : Γ ⊢[PRAAx] le one B) :
      Γ ⊢[PRAAx] decayPoint zero B ≐ GaussianRationalHorner.qzero :=
    (negative_congr (GaussianGammaRationalWendelBoundary.fraction_zero B hB)).eqTrans
      GaussianEulerBetaPrimitiveEvaluationPascal.negative_zero

/-- Exponentiating the exact radial sum gives the finite named product.
Each product row can use the cofinal schedule of the existing name. -/
theorem cross (f : PTm 2) (N B x : PTm n) (hB : Γ ⊢[PRAAx] le one B) :
    Γ ⊢[PRAAx] crossEquivalent decayF (coordinateProductF f) (decayData (ap2 (sumF f) N x) B)
      (coordinateProductData f N B x) := by
  let g := exponentBody f
  let y := base B x
  let S := GaussianNamedFiniteSumFamily.nameF constantF g
  let d := GaussianNamedFiniteSumFamily.data N y
  let r := decayPoint (ap2 (sumF f) N x) B
  have rows := rows_regular (Γ := Γ) g N y
  have rS := GaussianNamedFiniteSumFamily.regular (Γ := Γ) constantF g N y rows
  have eq := cross_trans _ _ _ _ _ _ (sum_cross g N y)
    (constant_data_cross _ _ (exponent_sum f N B x hB))
  have native := GaussianExponentialRadiusIndependence.independent_radii_proper S constantF
    (U S d) (U constantF r) d r (exponential_input _ _ rS) (exponential_input _ _ (constant_regular r)) eq
  exact cross_trans _ _ _ _ _ _ (cross_symm _ _ _ _ native) (exponential_product_cross constantF g N y rows)

#print axioms cross

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSchurGaussianRadialFactor
