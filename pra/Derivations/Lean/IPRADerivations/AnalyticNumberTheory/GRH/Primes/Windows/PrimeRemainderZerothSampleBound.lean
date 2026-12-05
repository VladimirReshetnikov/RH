import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderNormalizedEulerProjection
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderHarmonicBound
import IPRADerivations.Analysis.Exponential.Polynomials.GaussianRationalFactorialEulerSums

/-! A uniform finite bound for the literal normalized zeroth sampled
prefix, at its actual clipped cutoff. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderZerothSampleBound

open_ipra
open LeanProofs.IPRA
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.Products (fact)
open GammaEulerConstantName (mesh)
open GaussianCoefficientNameBounds (bounded_radius_mono_one subst_unit unit)
open GaussianDominantPairAlgebra (radius_bounded radiusPoint)
open GaussianHarmonicLogarithmName (clock)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalFactorialEulerSums (scale_zero_value)
open GaussianRationalFiniteSum (sum sum_canonical)
open GaussianRationalHorner (positive_product qmul qzero)
open GaussianRationalInvertibleNorm (qmul_roundtrip)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalReciprocal (bounded_product_one)
open GaussianRationalRiemannRefinement (constantBody constant_entry constant_sum termsDistance)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalTravelScaling (inverse_radius)
open GaussianReconstructionRoots (distance_zero_iff)
open GaussianRootSchedule (binaryLength binary_length_correct)
open PrimeRemainderEulerPrefixReadback (sampled_fold_as_euler_prefix selectedBody selected_at)
open PrimeRemainderGeometricHinge (lastCutoff)
open PrimeRemainderHarmonicBound (SmoothingData twistedResidue twisted_residue_le_two)
open PrimeRemainderNormalizedEulerProjection (normalizedSample)
open PrimeRemainderObservedEntryFold (Observation)
open PrimeRemainderSignedEulerPrefix (observedWeight observed_weight_bounded)
open SignedGammaWindowSelection.Grid (scalarAt)
open StandardGaussianFiniteFolds (naturalPoint)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem subst_scalarAt {m : ℕ} (σ : Fin n → PTm m) (f : PTm 1) (x : PTm n) :
    Syn.subst σ (scalarAt f x) = scalarAt f (Syn.subst σ x) := by
  simp only [scalarAt,Syn.subst_subst]

private theorem selected_row_bound (o : Observation) (smoothing : SmoothingData) (i B x : PTm n)
    (hi : Γ ⊢[PRAAx] le one i) (hB : Γ ⊢[PRAAx] le i (unit B))
    (hOrder : Γ ⊢[PRAAx] scalarAt o.order x ≐ zero) :
    Γ ⊢[PRAAx] bounded (inst2 (selectedBody o smoothing) i x) (two*B) one := by
  let R := twistedResidue (scalarAt smoothing.twist x) (scalarAt smoothing.modulus x) i
  have mask : Γ ⊢[PRAAx] bounded (naturalPoint R) two one :=
    bounded_radius_mono_one (twisted_residue_le_two _ _ i) (radius_bounded R one (le_refl _))
  have weight := observed_weight_bounded o i x B hi hB
  have cap : Γ ⊢[PRAAx] B*pw B (scalarAt o.order x) ≐ B :=
    (congrMul (.eqRefl _) ((congrAp2 powF hOrder (.eqRefl _)).eqTrans (pw_zero _))).eqTrans (Common.mul_one_right _)
  have w : Γ ⊢[PRAAx] bounded (observedWeight o i x) B one :=
    GaussianRationalReciprocal.bound_congr (.eqRefl _) cap (.eqRefl _) weight
  rw [selected_at]
  exact bounded_product_one mask w

/-- The original zeroth normalized sample has a displayed finite norm
bound, determined by its actual number of retained integer rows. -/
theorem normalized_sample_bound (o : Observation) (smoothing : SmoothingData) (x : PTm n)
    (hS : Γ ⊢[PRAAx] le one (scalarAt o.grid.denominator x))
    (hH : Γ ⊢[PRAAx] le one (scalarAt o.length x))
    (hN : Γ ⊢[PRAAx] le (scalarAt (lastCutoff o.grid (pred o.length)) x) (scalarAt smoothing.cutoff x))
    (hM : Γ ⊢[PRAAx] scalarAt smoothing.mesh x ≐ mesh (clock (scalarAt o.logarithmClock x)))
    (hL : Γ ⊢[PRAAx] le (scalarAt smoothing.mesh x*scalarAt smoothing.cutoff x) (scalarAt smoothing.horizon x))
    (hOrder : Γ ⊢[PRAAx] scalarAt o.order x ≐ zero) :
    let X := scalarAt (lastCutoff o.grid (pred o.length)) x
    Γ ⊢[PRAAx] bounded (normalizedSample o smoothing x) (X*(two*binaryLength X)) one := by
  intro X
  let N := scalarAt smoothing.cutoff x
  let F := fact N*fact (scalarAt smoothing.horizon x)
  let f := shiftBody (selectedBody o smoothing)
  let B := binaryLength X
  let V := sum f X x
  have hp : Γ ⊢[PRAAx] le one F := positive_product _ _ (GammaEulerMesh.factorial_positive _) (GammaEulerMesh.factorial_positive _)
  have equiv : Γ ⊢[PRAAx] normalizedSample o smoothing x ≐ V :=
    (qmul_congr (.eqRefl _) (sampled_fold_as_euler_prefix o smoothing x hS hH hN hM hL)).eqTrans
      (qmul_roundtrip (radiusPoint one F) (naturalPoint F) V (inverse_radius F one hp (le_refl _)) (sum_canonical _ _ _))
  have hx : Γ ⊢[PRAAx] le X (unit B) := (binary_length_correct X).andE₁
  have rows : Γ ⊢[PRAAx] termsDistance f constantBody X x qzero (two*B) one := by
    refine .allI (.impI ?_)
    let sh (t : PTm n) := Syn.shift t
    let i : PTm (n+1) := var 0
    let Δ := lt i (sh X) :: Γ.map Fm.shift
    have hi : Δ ⊢[PRAAx] lt i (sh X) := Prf.hyp0
    have hB : Δ ⊢[PRAAx] le (sh X) (unit (sh B)) := by
      simpa only [Δ,sh,Syn.shift,subst_unit] using (Order.shift_le hx).wk
    have order : Δ ⊢[PRAAx] scalarAt o.order (sh x) ≐ zero := by
      simpa only [Δ,sh,Syn.shift,subst_scalarAt,PTm.subst_zero] using (Order.shift_eq hOrder).wk
    have row := selected_row_bound o smoothing (succ i) (sh B) (sh x) (Common.one_le_succ i) (le_trans hi hB) order
    have dist := (distance_zero_iff _ _ _ (le_refl one)).iffMpr row
    simpa only [Δ,i,sh,Syn.shift,f,inst2_shiftBody,constant_entry,GaussianRationalHorner.subst_qzero,
      PTm.subst_succ,PTm.subst_mul,PTm.subst_zero] using dist
  have close := GaussianRationalRiemannRefinement.sum_distance f constantBody X x qzero _ one (le_refl _) rows
  have zeroSum := (constant_sum (Γ := Γ) (qzero : PTm n) X).eqTrans (scale_zero_value X)
  exact (distance_zero_iff _ _ _ (le_refl one)).iffMp
    (distance_congr equiv.eqSymm zeroSum (.eqRefl _) (.eqRefl _) close)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderZerothSampleBound
