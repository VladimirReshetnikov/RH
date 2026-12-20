import IPRADerivations.Analysis.Trigonometry.Arctangent.Machin.MachinFullTurnPeriod
import IPRADerivations.Analysis.Trigonometry.Cyclic.ExponentialRoots.RootWrappedProduct

/-! Wrapped multiplication for the actual finite roots, with the
full-turn contribution supplied by the literal Machin period. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CharacterCyclicRootMultiplication

open_ipra
open LeanProofs.IPRA.Analysis
open CharacterRootObservation (rootSample phaseInput)
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open CharacterRootWrappedProduct (wrapBudget root_sample_product_mod)
open CharacterMachinFullTurnPeriod (full_turn_sample_bound)
open ComplexLogarithmRemainder (code)
open GaussianRationalHorner (qmul qzero ofGaussian ofGaussian_canonical ofGaussian_represents
  zero_represents canonical_unique)
open GaussianRationalSyntheticDivision (qzero_canonical qmul_congr qmul_zero_left)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalReciprocal (qone)
open GaussianGammaCanonicalTailExponential (scalar_zero_point)
open GaussianRationalPolynomialExponential (scalarBody)
open GaussianRationalFiniteSum (sum_index_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

set_option maxHeartbeats 430000 in
/-- The sampled root at exponent zero is exactly one at every precision. -/
theorem root_at_zero (p h : PTm n) (hh : Γ ⊢[PRAAx] le one h) :
    Γ ⊢[PRAAx] rootSample p h zero ≐ qone := by
  have zeroFraction : Γ ⊢[PRAAx] ofGaussian (code (ZT.ofNat zero) (ZT.ofNat (two*zero))) h ≐ qzero := by
    ipra_rw [mul_zero two] using [ZT.subst_ofNat]
    exact canonical_unique _ _ _ h (ofGaussian_canonical _ _ hh) qzero_canonical hh
      (ofGaussian_represents _ _ hh) (zero_represents h)
  have zeroPhase : Γ ⊢[PRAAx] phaseInput p h zero ≐ qzero :=
    (qmul_congr zeroFraction (.eqRefl _)).eqTrans (qmul_zero_left _)
  exact (sum_index_congr scalarBody (.eqRefl _) zeroPhase).eqTrans (scalar_zero_point _)

def cyclicProductBudget : PTm n := wrapBudget (num 3+pw (num 3) (num 8))

theorem cyclic_root_product (p h r s t : PTm n)
    (hh : Γ ⊢[PRAAx] le one h) (hr : Γ ⊢[PRAAx] lt r h) (hs : Γ ⊢[PRAAx] lt s h)
    (hp : Γ ⊢[PRAAx] le (phasePrecisionFloor t) p) :
    Γ ⊢[PRAAx] distanceBounded (qmul (rootSample p h r) (rootSample p h s))
      (rootSample p h (rem (r+s) h)) cyclicProductBudget (pw two t) :=
  root_sample_product_mod p h r s t _ hh hr hs hp (full_turn_sample_bound p h t hh hp)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CharacterCyclicRootMultiplication
