import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderGeometricHinge
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderEulerWeightReadback
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderEntryFold
import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Gaussian.GaussianCommonDenominatorSum
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Mangoldt.FactorialLambda

/-! Normalize the literal finite geometric prime moment and read it as
the weighted sum of the original integer-indexed hinges. -/

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderZerothPrimeMass

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.AnalyticNumberTheory.FactorialLambda (lam_zero)
open LeanProofs.IPRA.AnalyticNumberTheory.HarmonicChebyshev (wt)
open LeanProofs.IPRA.AnalyticNumberTheory.Totatives (sg_le sg_lt)
open LeanProofs.IPRA.AnalyticNumberTheory.WeightedMangoldt (Lam)
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel sel_one sel_zero)
open LeanProofs.IPRA.Signum (sg)
open GaussianCommonDenominatorSum (radiusBody radiusData radius_body_at radius_sum subst_radiusData)
open GaussianDominantPairAlgebra (radius_congr radius_multiply radiusPoint subst_radiusPoint)
open GaussianRationalFiniteSum (sum)
open GaussianRationalHorner (positive_product qmul qzero subst_qmul subst_qzero)
open GaussianRationalSyntheticDivision (qmul_congr qmul_zero_left)
open NonprincipalExponentCoefficient (subst_naturalPoint)
open PrimeRemainderEntryFold (weightedBody)
open PrimeRemainderGeometricHinge (arithmeticCoefficient integerMassBody momentNumerator
  primeRemainderHinge prime_remainder_weighted_integer_mass weightedIntegerMassBody weighted_integer_mass_at)
open PrimeRemainderHarmonicBound (SmoothingData twistedResidue)
open SignedGammaWindowSelection (Grid)
open SignedGammaWindowSelection.Grid (scalarAt)
open StandardGaussianFiniteFolds (naturalPoint)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem scalar_subst {m : ℕ} (σ : Fin n → PTm m) (f : PTm 1) (y : PTm n) :
    Syn.subst σ (scalarAt f y) = scalarAt f (Syn.subst σ y) := by
  simp only [scalarAt,Syn.subst_subst]

def hingeDenominator (grid : Grid) (horizon : PTm 1) (x : PTm n) : PTm n :=
  let S := scalarAt grid.denominator x
  let E := pw (scalarAt grid.scale x) (num 3)
  let H := scalarAt horizon x
  succ S*(num 9*pw (succ S*pw (succ S) E) H)

ipra_subst hingeDenominator [scalar_subst,subst_ap2,PTm.subst_num,PTm.subst_succ]

theorem hinge_denominator_positive (grid : Grid) (horizon : PTm 1) (x : PTm n) :
    Γ ⊢[PRAAx] le one (hingeDenominator grid horizon x) := by
  let S := succ (scalarAt grid.denominator x)
  let E := pw (scalarAt grid.scale x) (num 3)
  have hS : Γ ⊢[PRAAx] le one S := Common.one_le_succ _
  have base : Γ ⊢[PRAAx] le one (S*pw S E) := positive_product S (pw S E) hS (pw_one_le hS E)
  exact positive_product _ _ hS (positive_product _ _ (Common.one_le_succ (num 8)) (pw_one_le base _))

def clippedHinge (grid : Grid) (horizon : PTm 1) (i x : PTm n) : PTm n :=
  sel (sg (monus i zero)) (radiusPoint (inst2 (integerMassBody grid horizon) i x) (hingeDenominator grid horizon x)) qzero

ipra_subst clippedHinge
  [sel,sg,subst_inst2,subst_radiusPoint,subst_hingeDenominator,subst_qzero,PTm.subst_succ,PTm.subst_zero]

def clippedBody (grid : Grid) (horizon : PTm 1) : PTm 2 := clippedHinge grid horizon (var 0) (var 1)

theorem clipped_body_at (grid : Grid) (horizon : PTm 1) (i x : PTm n) :
    inst2 (clippedBody grid horizon) i x = clippedHinge grid horizon i x := by
  simp only [clippedBody,inst2,subst_clippedHinge,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]

private theorem coefficient_at_zero (data : SmoothingData) (x : PTm n) :
    Γ ⊢[PRAAx] inst2 (arithmeticCoefficient data) zero x ≐ zero := by
  let M := scalarAt data.mesh x
  let F := fact (scalarAt data.horizon x)
  have L : Γ ⊢[PRAAx] Lam wt zero (pairT M F) ≐ zero := lam_zero wt _
  unfold arithmeticCoefficient inst2
  simp only [scalarAt,PTm.subst_mul,subst_ap2,subst_pairT,subst_inst2,Syn.subst_subst,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one,PTm.subst_zero]
  exact mul_eq_zero_of_left (mul_eq_zero_of_right L)

private theorem weighted_at (w f : PTm 2) (i x : PTm n) :
    inst2 (weightedBody w f) i x = qmul (naturalPoint (inst2 w i x)) (inst2 f i x) := by
  simp only [weightedBody,subst_qmul,subst_naturalPoint,inst2]

private theorem row_read (grid : Grid) (horizon : PTm 1) (data : SmoothingData) (i x : PTm n) :
    let f := weightedIntegerMassBody grid horizon data
    let w := arithmeticCoefficient data
    let d := hingeDenominator grid horizon x
    Γ ⊢[PRAAx] inst2 (radiusBody f) i (radiusData one d x) ≐ inst2 (weightedBody w (clippedBody grid horizon)) i x := by
  intro f w d
  let V := inst2 (integerMassBody grid horizon) i x
  let W := inst2 w i x
  have shape : inst2 f i x = W*V := weighted_integer_mass_at grid horizon data i x
  have coefficient : Γ ⊢[PRAAx] one*inst2 f i x ≐ W*V := by
    rw [shape]
    exact one_mul _
  have unpack := (radius_body_at (Γ := Γ) f one d x i).eqTrans
    (radius_congr coefficient (.eqRefl d))
  rw [weighted_at,clipped_body_at]
  refine (lt_or_le zero i).orE ?_ ?_
  · let Δ := lt zero i::Γ
    have gate : Δ ⊢[PRAAx] clippedHinge grid horizon i x ≐ radiusPoint V d := sel_one (sg_lt Prf.hyp0)
    have prod : Δ ⊢[PRAAx] qmul (naturalPoint W) (radiusPoint V d) ≐ radiusPoint (W*V) d :=
      (radius_multiply W one V d (le_refl _) (hinge_denominator_positive grid horizon x)).eqTrans
        (radius_congr (.eqRefl _) (one_mul d))
    exact unpack.wk.eqTrans (prod.eqSymm.eqTrans (qmul_congr (.eqRefl _) gate.eqSymm))
  · let Δ := le i zero::Γ
    have hz : Δ ⊢[PRAAx] i ≐ zero := (monus_zero i).eqSymm.eqTrans Prf.hyp0
    have atZero : Δ ⊢[PRAAx] W ≐ zero :=
      (congrInst2 w hz (.eqRefl x)).eqTrans (coefficient_at_zero data x)
    have gate : Δ ⊢[PRAAx] clippedHinge grid horizon i x ≐ qzero := sel_zero (sg_le Prf.hyp0)
    have hD := hinge_denominator_positive (Γ := Δ) grid horizon x
    have zeroRad : Δ ⊢[PRAAx] radiusPoint zero d ≐ qzero :=
      (radius_congr (zero_mul d).eqSymm (one_mul d).eqSymm).eqTrans
        ((GaussianEulerIncompleteFactorialDenominator.radius_rescale zero one d (le_refl _) hD).eqTrans
          PrimeRemainderEulerWeightReadback.natural_zero)
    have endL : Δ ⊢[PRAAx] radiusPoint (W*V) d ≐ qzero := (radius_congr (mul_eq_zero_of_left atZero) (.eqRefl d)).eqTrans zeroRad
    have endR := (qmul_congr ((PrimeRemainderEulerWeightReadback.natural_congr atZero).eqTrans
      PrimeRemainderEulerWeightReadback.natural_zero) gate).eqTrans (qmul_zero_left qzero)
    exact unpack.wk.eqTrans (endL.eqTrans endR.eqSymm)

def normalizedPrimeMass (grid : Grid) (horizon : PTm 1) (data : SmoothingData) (x : PTm n) : PTm n :=
  let K := scalarAt data.cutoff x
  let F := fact K*fact (scalarAt data.horizon x)
  let H := scalarAt horizon x
  radiusPoint (momentNumerator (primeRemainderHinge grid horizon data) H (succ K) x)
    (F*hingeDenominator grid horizon x)

/-- The actual natural finite moment equals the normalized weighted
Gaussian fold of the original clipped integer hinges. -/
theorem normalized_prime_mass_readback (grid : Grid) (horizon : PTm 1) (data : SmoothingData) (x : PTm n) :
    let K := scalarAt data.cutoff x
    let F := fact K*fact (scalarAt data.horizon x)
    let w := arithmeticCoefficient data
    Γ ⊢[PRAAx] normalizedPrimeMass grid horizon data x ≐
      qmul (radiusPoint one F) (sum (weightedBody w (clippedBody grid horizon)) (succ K) x) := by
  intro K F w
  let d := hingeDenominator grid horizon x
  let f := weightedIntegerMassBody grid horizon data
  let g := weightedBody w (clippedBody grid horizon)
  let M := ap2 (sumF f) (succ K) x
  have hd := hinge_denominator_positive (Γ := Γ) grid horizon x
  have hf : Γ ⊢[PRAAx] le one F := positive_product _ _ (GammaEulerMesh.factorial_positive _) (GammaEulerMesh.factorial_positive _)
  have read : Γ ⊢[PRAAx] sum (radiusBody f) (succ K) (radiusData one d x) ≐ radiusPoint M d :=
    (radius_sum f one d x (succ K) hd).eqTrans (radius_congr (one_mul M) (.eqRefl d))
  have rows : Γ ⊢[PRAAx] sum (radiusBody f) (succ K) (radiusData one d x) ≐ sum g (succ K) x := by
    refine GaussianRationalFiniteSum.sum_congr_bounded _ _ (succ K) _ _ (.allI (.impI ?_))
    simpa only [Syn.shift,subst_radiusData,subst_hingeDenominator,PTm.subst_succ,PTm.subst_zero,d] using
      (row_read grid horizon data (var 0) (Syn.shift x))
  exact (radius_congr (prime_remainder_weighted_integer_mass grid horizon data x) (.eqRefl _)).eqTrans
    (((radius_multiply one F M d hf hd).eqTrans (radius_congr (one_mul M) (.eqRefl _))).eqSymm.eqTrans
      (qmul_congr (.eqRefl _) (read.eqSymm.eqTrans rows)))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderZerothPrimeMass
