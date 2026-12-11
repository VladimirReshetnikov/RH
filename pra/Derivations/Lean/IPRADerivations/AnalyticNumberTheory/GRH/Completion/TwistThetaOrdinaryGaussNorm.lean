import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOrdinaryGaussPhase
import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Phases.CharacterAdditiveCycleCancellation
import IPRADerivations.Analysis.Polynomials.Coefficients.GaussianRationalCoefficientScaling
import IPRADerivations.Analysis.Euler.Integration.Decay.GaussianEulerDecayOrder

/-! The literal Gauss sum of the ordinary quadratic twist has squared
norm approaching its prime modulus at an explicit native rate. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOrdinaryGaussNorm

open_ipra
open LeanProofs.IPRA.Analysis
open CharacterAdditiveCycleCancellation (additiveCycle nonidentity_additive_cycle_bound)
open CharacterCyclicRootMultiplication (cyclicProductBudget)
open CharacterRootConjugateComplement (innerProductBudget)
open CharacterRootObservation (rootSample subst_rootSample rootSample_canonical)
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open CharacterRootSeparation (separationPrecision separationDenominator)
open ChangedLevelPrimeIdentity (root_at_zero)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianEuclideanDistanceName (fraction)
open GaussianRationalCoefficientScaling (qmul_add)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric distance_triangle_same)
open GaussianRationalFiniteSum (sum sum_canonical)
open GaussianRationalFubini (column columnFirst columnSumBody column_sum_at fubini rowFirst)
open GaussianRationalHorner (qadd qmul qzero ofGaussian_canonical)
open GaussianRationalMetric (bounded distanceBounded qsub)
open GaussianRationalMonicReconstruction (spike spikeBody spikeData spikeSum spike_hit spike_miss spike_body_at spike_sum active_on
  subst_spikeData)
open GaussianRationalNaturalScale (naturalPoint natural_point_zero subst_naturalPoint)
open GaussianRationalNormSquareTransport (value)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalSyntheticDivision (qone qadd_congr qmul_congr qsub_congr qadd_sub_cancel qmul_zero_right)
open GaussianReciprocalHorner (qmul_one_right)
open RationalGaussianEmbedding (embed embed_congr embed_add embed_one)
open RationalIntegerNormalization (normalize normalize_preserves_value)
open TwistThetaOrdinaryGaussPhase (shiftedPhaseMatrix shifted_phase_column shifted_phase_distance)
open TwistThetaOrdinaryGaussRows (gaussSum gauss_square_as_matrix pairedMatrix)
open TwistThetaPairExpansion (signedPoint)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem embedded_natural (A : PTm n) : Γ ⊢[PRAAx] embed (fraction A one) ≐ naturalPoint A :=
  GaussianEulerDecayOrder.fraction_embedding A one (le_refl one)

private theorem complete_signed_increment (A : PTm n) :
    Γ ⊢[PRAAx] qadd (signedPoint A one) qone ≐ naturalPoint A := by
  let a : ZT n := ⟨A, one⟩
  let b : ZT n := ZT.ofNat one
  have read : Γ ⊢[PRAAx] RationalArithmetic.add (normalize a one) (normalize b one) ≐ fraction A one := by
    refine RationalFiniteSum.canonical_equal _ _ _ _ _ _ (RationalArithmetic.add_guard _ _)
      (RationalNormalForm.normalize_well_formed _ _ (le_refl one))
      (RationalRepresentations.represents_add _ _ _ _ _ _
        (normalize_preserves_value _ _ (le_refl one)) (normalize_preserves_value _ _ (le_refl one)))
      (normalize_preserves_value _ _ (le_refl one)) (by ipra_le 0) (le_refl one) (ZT.derive ?_)
    simp only [ZT.toZ_mul, ZT.toZ_add, ZT.toZ_ofNat]
    try dsimp only [a, b, ZT.toZ, ZT.ofNat]
    ipra_simps
    ring
  have bOne : Γ ⊢[PRAAx] embed (normalize b one) ≐ qone := embed_one
  have sum := (qadd_congr (.eqRefl (embed (normalize a one))) bOne.eqSymm).eqTrans (embed_add _ _).eqSymm
  exact sum.eqTrans ((embed_congr read).eqTrans (embedded_natural A))

def phaseBody : PTm 2 :=
  let d := sndT (var 1)
  rootSample (sndT d) (fstT d) (var 0)

private theorem phase_body_at (P p h : PTm n) :
    Γ ⊢[PRAAx] inst2 phaseBody h (pairT P (pairT P p)) ≐ rootSample p P h := by
  simp only [phaseBody, inst2, subst_rootSample, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  have e := snd_pair (Γ := Γ) P (pairT P p)
  ipra_congr (rootSample (var 0) (var 1) (var 2) : PTm 3)
    with [e.sndE, e.fstE, .eqRefl h] using [subst_rootSample]

private theorem impulse_at (P p h : PTm n) (hP : Γ ⊢[PRAAx] le one P) (hh : Γ ⊢[PRAAx] lt h P) :
    Γ ⊢[PRAAx] qmul (rootSample p P h) (naturalPoint (P*eqb (rem h P) zero)) ≐ spike zero (naturalPoint P) h := by
  let r := rootSample p P h
  have remRead := (Division.div_mod_of_lt (Common.pos_of_one_le hP) hh).andE₂
  let B := eqb (rem h P) zero
  have read : Γ ⊢[PRAAx] B ≐ eqb h zero := Common.congrEqb remRead (.eqRefl zero)
  ipra_cases (eq_or_ne h zero) as [yes, no] with [hP, read]
  · have phase : (h ≐ zero) :: Γ ⊢[PRAAx] r ≐ qone := by
      have phaseRead : (h ≐ zero) :: Γ ⊢[PRAAx] rootSample p P h ≐ rootSample p P zero := by
        ipra_congr (rootSample (var 0) (var 1) (var 2) : PTm 3) with [.eqRefl p, .eqRefl P, yes] using [subst_rootSample]
      exact phaseRead.eqTrans (root_at_zero p P hP)
    have base : (h ≐ zero) :: Γ ⊢[PRAAx] naturalPoint (P*B) ≐ naturalPoint P := by
      ipra_congr (naturalPoint (var 0) : PTm 1)
        with [(congrMul (.eqRefl P) (read.eqTrans (eqb_of_eq yes))).eqTrans (Common.mul_one_right P)]
        using [subst_naturalPoint]
    exact (qmul_congr phase base).eqTrans ((GaussianRationalPowerAlgebra.qmul_commutative qone (naturalPoint P)).eqTrans
      ((qmul_one_right _ (ofGaussian_canonical _ _ (le_refl one))).eqTrans (spike_hit _ _ _ yes).eqSymm))
  · have base : (neg (h ≐ zero)) :: Γ ⊢[PRAAx] naturalPoint (P*B) ≐ qzero := by
      refine (?_ : _ ⊢[PRAAx] naturalPoint (P*B) ≐ naturalPoint zero).eqTrans natural_point_zero
      ipra_congr (naturalPoint (var 0) : PTm 1)
        with [(congrMul (.eqRefl P) (read.eqTrans (eqb_of_ne no))).eqTrans (mul_zero P)] using [subst_naturalPoint]
    exact (qmul_congr (.eqRefl r) base).eqTrans ((qmul_zero_right r).eqTrans (spike_miss _ _ _ no).eqSymm)

private theorem phase_column_increment (P p h : PTm n)
    (hp : Γ ⊢[PRAAx] Primes.prime P) (odd : Γ ⊢[PRAAx] par P ≐ one) (hh : Γ ⊢[PRAAx] lt h P) :
    Γ ⊢[PRAAx] qadd (column shiftedPhaseMatrix h P (pairT P p)) (rootSample p P h) ≐ spike zero (naturalPoint P) h := by
  let r := rootSample p P h
  let Z := P*eqb (rem h P) zero
  have hP := le_trans Common.one_le_two hp.andE₁
  have exactColumn := shifted_phase_column P p h hp odd
  have read : Γ ⊢[PRAAx] qadd (qmul r (signedPoint Z one)) r ≐ qmul r (naturalPoint Z) :=
    (qadd_congr (.eqRefl _) (qmul_one_right r (rootSample_canonical _ _ _)).eqSymm).eqTrans
      ((qmul_add r (signedPoint Z one) qone).eqSymm.eqTrans (qmul_congr (.eqRefl _) (complete_signed_increment Z)))
  exact (qadd_congr exactColumn (.eqRefl r)).eqTrans (read.eqTrans (impulse_at P p h hP hh))

set_option maxHeartbeats 850000 in
/-- Add back the literal complete additive cycle. The remaining finite
sum has exactly the sole origin impulse of size P. -/
theorem model_plus_additive_cycle (P p : PTm n) (hp : Γ ⊢[PRAAx] Primes.prime P) (odd : Γ ⊢[PRAAx] par P ≐ one) :
    Γ ⊢[PRAAx] qadd (rowFirst shiftedPhaseMatrix P P (pairT P p)) (additiveCycle p P one) ≐ naturalPoint P := by
  let d := pairT P (pairT P p)
  let v := naturalPoint P
  let f := columnSumBody shiftedPhaseMatrix
  have hP := le_trans Common.one_le_two hp.andE₁
  have roots : Γ ⊢[PRAAx] sum phaseBody P d ≐ additiveCycle p P one := by
    unfold additiveCycle
    ipra_qsum_congr [hi] with [hP] using [d, CharacterAdditiveCycleCancellation.subst_data]
    ipra_scope i sh Δ
    have r : Δ ⊢[PRAAx] rem (one*i) (sh P) ≐ i :=
      (congrAp2 remF (one_mul i) (.eqRefl _)).eqTrans ((Division.div_mod_of_lt (Common.pos_of_one_le hP) hi).andE₂)
    have point : Δ ⊢[PRAAx] rootSample (sh p) (sh P) (rem (one*i) (sh P)) ≐ rootSample (sh p) (sh P) i := by
      ipra_congr (rootSample (var 0) (var 1) (var 2) : PTm 3) with [.eqRefl _, .eqRefl _, r] using [subst_rootSample]
    exact (phase_body_at (sh P) (sh p) i).eqTrans
      (((CharacterAdditiveCycleCancellation.row_at (sh p) (sh P) one i).eqTrans point).eqSymm)
  have impulse : Γ ⊢[PRAAx] sum (GaussianRationalFiniteSum.addBody f phaseBody) P d ≐ spikeSum zero v P := by
    unfold spikeSum
    ipra_qsum_congr [hi] with [hp, odd]
      using [d, f, v, subst_spikeData, subst_naturalPoint, LeanProofs.IPRA.AnalyticNumberTheory.Fermat.subst_prime, par]
    ipra_scope i sh Δ
    have read := qadd_congr (Γ := Δ) (.eqRefl (column shiftedPhaseMatrix i (sh P) (pairT (sh P) (sh p)))) (phase_body_at (sh P) (sh p) i)
    exact read.eqTrans ((phase_column_increment (sh P) (sh p) i hp odd hi).eqTrans
      (spike_body_at zero (naturalPoint (sh P)) i).eqSymm)
  have combined := qadd_congr (GaussianRationalFubini.fubini shiftedPhaseMatrix P P (pairT P p)) roots.eqSymm
  exact combined.eqTrans ((GaussianRationalFiniteSum.sum_add f phaseBody P d).eqSymm.eqTrans (impulse.eqTrans
    ((spike_sum zero v P (ofGaussian_canonical _ _ (le_refl one))).eqTrans (active_on zero v P hP))))

/-- Native ordinary Gauss energy. The exact literal sample occurs at
clock p, and the bound holds at every funded target phase clock s. -/
theorem ordinary_gauss_norm_square (P p s : PTm n)
    (hp : Γ ⊢[PRAAx] Primes.prime P) (odd : Γ ⊢[PRAAx] par P ≐ one)
    (sep : Γ ⊢[PRAAx] le (separationPrecision P) s) (clock : Γ ⊢[PRAAx] le (phasePrecisionFloor s) p) :
    Γ ⊢[PRAAx] distanceBounded (value (gaussSum P p)) (embed (fraction P one))
      (P*(P*innerProductBudget)+P*cyclicProductBudget*separationDenominator P) (unit s) := by
  let d := pairT P p
  let G := gaussSum P p
  let F := rowFirst shiftedPhaseMatrix P P d
  let v := naturalPoint P
  let R := additiveCycle p P one
  have hP := le_trans Common.one_le_two hp.andE₁
  have rootCycle := nonidentity_additive_cycle_bound p P one s hP
    (le_congr (.eqRefl one) ((Division.div_mod_of_lt (Common.pos_of_one_le hP) hp.andE₁).andE₂).eqSymm (le_refl one)) sep clock
  have delta : Γ ⊢[PRAAx] qsub v F ≐ R :=
    (qsub_congr (model_plus_additive_cycle P p hp odd).eqSymm (.eqRefl F)).eqTrans
      (qadd_sub_cancel F R (sum_canonical _ _ _))
  have second := distance_symmetric _ _ _ _ (unit_positive s) (bound_congr delta.eqSymm (.eqRefl _) (.eqRefl _) rootCycle)
  have first := distance_congr (gauss_square_as_matrix P p hP) (.eqRefl F) (.eqRefl _) (.eqRefl _)
    (shifted_phase_distance P p s hp clock)
  have total := distance_triangle_same (value G) F v _ _ _ (unit_positive s) first second
  exact distance_congr (.eqRefl _) (embedded_natural P).eqSymm (.eqRefl _) (.eqRefl _) total

#print axioms model_plus_additive_cycle
#print axioms ordinary_gauss_norm_square

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOrdinaryGaussNorm
