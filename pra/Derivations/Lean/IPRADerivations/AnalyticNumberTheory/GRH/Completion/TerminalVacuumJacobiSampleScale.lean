import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiCoordinateScale
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiDerivativeRows
import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Phases.CharacterRootPhaseArithmetic

/-! The exact finite holomorphic Fourier rows and their derivative
coefficients depend on the rational chart point and damping. A positive
common scale changes neither sampled row at fixed observation clocks. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSampleScale

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.DiophantineNumberTheory.SignedEuclidean (remainder subst_remainder)
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_congr zabs_scale)
open CharacterRootObservation (rootSample subst_rootSample)
open CharacterRootPhaseArithmetic (rootSample_scale_order)
open GaussianEulerDecayMesh (observation subst_observation observation_rescale)
open GaussianRationalSyntheticDivision (qmul_congr)
open LogisticName (monus_scale)
open TerminalVacuumJacobiCoordinateScale (scaled signed_scale euclidean_scale)
open TerminalVacuumJacobiDerivativeRows (derivativeSample)
open TerminalVacuumJacobiGaugeCoordinates (base holomorphicIndex radialSquare radialCorrection)
open TerminalVacuumJacobiGaugeSamples (holomorphicSample rotation denominator denominator_positive)
open TerminalVacuumJacobiNativeSlope (signedSlope subst_signedSlope)
open TerminalVacuumJacobiSummand (halfIndex wave phaseOrder order_positive)
open TerminalVacuumSignedPhaseMod (phase_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (Q.mk Γ t)

private theorem wave_eq (m N : PTm n) (b i i' : ZT n) (same : Γ ⊢[PRAAx] ZT.eq i' i) :
    Γ ⊢[PRAAx] ZT.eq (wave (m*N) (scaled m b) i') (ZT.ofNat m*wave N b i) := by
  apply ZT.derive
  simp only [wave,halfIndex, ZT.toZ_mul, ZT.toZ_add, ZT.toZ_ofNat, ZT.toZ_eq same,
    ZT.toZ_eq (signed_scale (Γ := Γ) m b), ZT.toZ_mul, ZT.toZ_ofNat]
  ipra_simps
  ring

private theorem phase_index_eq (m N : PTm n) (a b i i' : ZT n) (same : Γ ⊢[PRAAx] ZT.eq i' i) :
    Γ ⊢[PRAAx] ZT.eq (holomorphicIndex (m*N) (scaled m a) (scaled m b) i')
      (scaled (m*m) (holomorphicIndex N a b i)) := by
  apply ZT.derive
  rw [ZT.toZ_eq (signed_scale (Γ := Γ) (m*m) (holomorphicIndex N a b i))]
  simp only [holomorphicIndex,base,halfIndex,ZT.toZ_mul,ZT.toZ_add,ZT.toZ_ofNat,ZT.toZ_eq same,
    ZT.toZ_eq (signed_scale (Γ := Γ) m a), ZT.toZ_eq (signed_scale (Γ := Γ) m b)]
  ipra_simps
  ring

private theorem radial_correction_eq (m H : PTm n) (b : ZT n) :
    Γ ⊢[PRAAx] radialCorrection (m*H) (scaled m b) ≐ (m*m)*radialCorrection H b := by
  let F := m*m
  let z := zabs b
  let z' := zabs (scaled m b)
  have e : Γ ⊢[PRAAx] z' ≐ m*z :=
    (zabs_congr (ZT.toZ_eq (signed_scale (Γ := Γ) m b))).eqTrans (zabs_scale m b)
  have hsq : Γ ⊢[PRAAx] (m*H)*(m*H) ≐ F*(H*H) := by unfold F; ipra_ring
  have zsq : Γ ⊢[PRAAx] z'*z' ≐ F*(z*z) := (congrMul e e).eqTrans (by unfold F; ipra_ring)
  have balance : Γ ⊢[PRAAx] monus ((m*H)*(m*H)) (z'*z') ≐ monus (F*(H*H)) (F*(z*z)) := by
    ipra_congr (monus (var 0) (var 1) : PTm 2) with [hsq,zsq]
  have res := congrMul (.eqRefl (num 4)) (balance.eqTrans (monus_scale (H*H) (z*z) F))
  exact res.eqTrans (by unfold radialCorrection z F; ipra_ring)

private theorem radial_square_eq (m N H : PTm n) (b i i' : ZT n) (same : Γ ⊢[PRAAx] ZT.eq i' i) :
    Γ ⊢[PRAAx] radialSquare (m*N) (m*H) (scaled m b) i' ≐ (m*m)*radialSquare N H b i := by
  let W := zabs (wave N b i)
  let R := radialCorrection H b
  have e : Γ ⊢[PRAAx] zabs (wave (m*N) (scaled m b) i') ≐ m*W :=
    (zabs_congr (ZT.toZ_eq (wave_eq m N b i i' same))).eqTrans (zabs_scale _ _)
  exact (congrAdd (congrMul e e) (radial_correction_eq m H b)).eqTrans
    (by change Γ ⊢[PRAAx] (m*W)*(m*W)+(m*m)*R ≐ (m*m)*(W*W+R); ipra_ring)

private theorem rotation_eq (p m N : PTm n) (a b i i' : ZT n)
    (hm : Γ ⊢[PRAAx] le one m) (hN : Γ ⊢[PRAAx] le one N) (same : Γ ⊢[PRAAx] ZT.eq i' i) :
    Γ ⊢[PRAAx]
      rotation p (m*N) (holomorphicIndex (m*N) (scaled m a) (scaled m b) i') ≐
      rotation p N (holomorphicIndex N a b i) := by
  let F := m*m
  let O := phaseOrder N
  let P := phaseOrder (m*N)
  let z := holomorphicIndex N a b i
  let z' := holomorphicIndex (m*N) (scaled m a) (scaled m b) i'
  have hF : Γ ⊢[PRAAx] le one F := Common.one_le_mul _ _ hm hm
  have hO : Γ ⊢[PRAAx] le one O := order_positive N hN
  have hP := order_positive (m*N) (Common.one_le_mul _ _ hm hN)
  have ep : Γ ⊢[PRAAx] P ≐ F*O := by unfold P O F phaseOrder; ipra_ring
  have ez : Γ ⊢[PRAAx] ZT.eq (z'-scaled F z) (ZT.ofNat P*ZT.ofNat zero) := by
    have e : Γ ⊢[PRAAx] ZT.eq z' (scaled F z) := phase_index_eq m N a b i i' same
    ipra_lc ZT.toZ_eq e
  have agree := phase_congr p P z' (scaled F z) (ZT.ofNat zero) hP ez
  have remScale : Γ ⊢[PRAAx] remainder (scaled F z) P ≐ F*remainder z O := by
    have read : Γ ⊢[PRAAx] remainder (scaled F z) P ≐ remainder (scaled F z) (F*O) := by
      unfold scaled
      ipra_congr (remainder ⟨var 0,var 1⟩ (var 2) : PTm 3) with [.eqRefl _,.eqRefl _,ep]
        using [subst_remainder,ZT.subst]
    exact read.eqTrans (euclidean_scale F O z hF hO).andE₂
  have read : Γ ⊢[PRAAx] rootSample p P (remainder (scaled F z) P) ≐ rootSample p (F*O) (F*remainder z O) := by
    ipra_congr (rootSample (var 0) (var 1) (var 2) : PTm 3) with [.eqRefl p,ep,remScale] using [subst_rootSample]
  exact agree.eqTrans (read.eqTrans (rootSample_scale_order p O (remainder z O) F hO hF))

/-- The literal Fourier sample is invariant under common refinement
of the denominator, signed numerators and damping horizon. -/
theorem value_sample_scale (p q m N c e H : PTm n) (a b i i' : ZT n)
    (hm : Γ ⊢[PRAAx] le one m) (hN : Γ ⊢[PRAAx] le one N) (he : Γ ⊢[PRAAx] le one e)
    (same : Γ ⊢[PRAAx] ZT.eq i' i) :
    Γ ⊢[PRAAx] holomorphicSample p q (m*N) c e (m*H) (scaled m a) (scaled m b) i' ≐
      holomorphicSample p q N c e H a b i := by
  let F := m*m
  let S := radialSquare N H b i
  let D := denominator N e
  have hF : Γ ⊢[PRAAx] le one F := Common.one_le_mul _ _ hm hm
  have hD : Γ ⊢[PRAAx] le one D := denominator_positive N e hN he
  have red := radial_square_eq m N H b i i' same
  have atA : Γ ⊢[PRAAx] c*radialSquare (m*N) (m*H) (scaled m b) i' ≐ (c*S)*F :=
    (congrMul (.eqRefl _) red).eqTrans (by unfold F S; ipra_ring)
  have atD : Γ ⊢[PRAAx] denominator (m*N) e ≐ D*F := by unfold D F denominator; ipra_ring
  have read : Γ ⊢[PRAAx]
      observation (c*radialSquare (m*N) (m*H) (scaled m b) i') (denominator (m*N) e) q ≐
      observation ((c*S)*F) (D*F) q := by
    ipra_congr (observation (var 0) (var 1) (var 2) : PTm 3) with [atA,atD,.eqRefl q] using [subst_observation]
  exact qmul_congr (read.eqTrans (observation_rescale (c*S) D F q hD hF)) (rotation_eq p m N a b i i' hm hN same)

/-- The actual signed derivative row is invariant under the same
coordinate refinement, with its literal π slope retained. -/
theorem derivative_sample_scale (p q m N c e H h : PTm n) (a b i i' : ZT n)
    (hm : Γ ⊢[PRAAx] le one m) (hN : Γ ⊢[PRAAx] le one N) (he : Γ ⊢[PRAAx] le one e)
    (same : Γ ⊢[PRAAx] ZT.eq i' i) :
    Γ ⊢[PRAAx] derivativeSample p q (m*N) c e (m*H) h (scaled m a) (scaled m b) i' ≐
      derivativeSample p q N c e H h a b i := by
  have slope : Γ ⊢[PRAAx] signedSlope h (halfIndex i') ≐ signedSlope h (halfIndex i) := by
    -- Both slopes have identical real and signed imaginary values.
    apply GaussianGammaFiniteValueProperness.fraction_equal
    · exact (TwistThetaGaussianSchedule.pi_guard (Γ := Γ) h).andE₁
    · apply GaussianRootAlgebra.equal_of_values
      · simp only [ComplexLogarithmRemainder.eval_re_code,ZT.toZ_ofNat]
      · simp only [ComplexLogarithmRemainder.eval_im_code,halfIndex,ZT.toZ_mul,ZT.toZ_add,ZT.toZ_ofNat,ZT.toZ_eq same]
  exact qmul_congr (value_sample_scale p q m N c e H a b i i' hm hN he same) slope

#print axioms value_sample_scale
#print axioms derivative_sample_scale

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSampleScale
