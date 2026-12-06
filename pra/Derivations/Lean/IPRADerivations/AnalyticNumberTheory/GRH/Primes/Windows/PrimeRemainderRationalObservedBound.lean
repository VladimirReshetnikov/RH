import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderRationalMeshEntryTransport

/-! The actual finite switched mean and its exact rational prefactor
have a common norm bound independent of the coarse denominator. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderRationalObservedBound

open_ipra
open LeanProofs.IPRA.Analysis
open CharacterRootPhaseCutoffs (phasePrecisionFloor subst_phasePrecisionFloor)
open GaussianCoefficientNameBounds (bounded_radius_mono bounded_radius_mono_one unit unit_positive)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono_den distance_symmetric norm_from_distance_same)
open GaussianRationalFactorialEulerSums (scale_zero_value)
open GaussianRationalFiniteSum (sum sum_multiply)
open GaussianRationalHorner (qmul qzero subst_qzero)
open GaussianRationalMetric (bounded)
open GaussianRationalReciprocal (bound_congr bounded_product_one)
open GaussianRationalRiemannRefinement (constantBody constant_entry constant_sum sum_distance termsDistance)
open GaussianReciprocalHorner (qmul_associative)
open GaussianReconstructionRoots (distance_zero_iff)
open GaussianRootSchedule (binaryLength binary_length_correct subst_binaryLength)
open PrimeRemainderDirectTwistedColumn (twistCost)
open PrimeRemainderDirectTwistedFubini (parameters weightedBody)
open PrimeRemainderHarmonicBound (twistedResidue twisted_residue_le_two)
open PrimeRemainderLegendreSampleReadback (twistPhaseClock)
open PrimeRemainderRationalActiveFold (observedInput observedRows observed_row_at)
open PrimeRemainderRationalEntryCaps (observed_weight_cap)
open PrimeRemainderRationalEntryProjection (residue_row_against_observed)
open PrimeRemainderRationalMeshEntryTransport (shift_observed_input shift_twist_phase)
open PrimeRemainderSignedLocalMean (meanFactor)
open PrimeRemainderVariableFiniteEuler (entryWeight observedMean weightBody weightData)
open RetainedCharacterColumnCancellation (relativeColumnPrecision subst_relativeColumnPrecision)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def observedCap (C : PTm n) : PTm n := binaryLength C*(twistCost+num 4)

private theorem shift_observedCap (C : PTm n) : Syn.shift (observedCap C) = observedCap (Syn.shift C) := by
  simp only [observedCap,twistCost,CharacterCyclicRootMultiplication.cyclicProductBudget,
    CharacterRootWrappedProduct.wrapBudget,CharacterRootPhaseCutoffs.productBudget,
    Syn.shift,subst_binaryLength,PTm.subst_num,PTm.subst_mul,PTm.subst_add,PTm.subst_succ,PTm.subst_zero,subst_ap2,pw]

theorem observed_row_bound (q d c l K b m i B e : PTm n)
    (hb : Γ ⊢[PRAAx] le one b)
    (ht : Γ ⊢[PRAAx] le (succ i) (unit B))
    (hq : Γ ⊢[PRAAx] le one q) (hd : Γ ⊢[PRAAx] Primes.prime d)
    (ho : Γ ⊢[PRAAx] par d ≐ one) (hc : Γ ⊢[PRAAx] gcd q d ≐ one)
    (ha : Γ ⊢[PRAAx] le (twistPhaseClock d e) c)
    (hr : Γ ⊢[PRAAx] le (phasePrecisionFloor (relativeColumnPrecision q e)) c) :
    Γ ⊢[PRAAx] bounded (inst2 observedRows i (observedInput q d c l K b m))
      (B*(twistCost+num 4)) one := by
  let t := succ i
  let W := entryWeight l K (b+m) b t
  let Z := radiusPoint (twistedResidue d q t) one
  let R := radiusPoint b (b+m)
  have wu := observed_weight_cap l K b m t B ht
  have mask : Γ ⊢[PRAAx] bounded Z two one :=
    bounded_radius_mono_one (twisted_residue_le_two d q t) (radius_bounded _ _ (le_refl one))
  have base := bounded_product_one mask wu
  have du := unit_positive (Γ := Γ) e
  have close := residue_row_against_observed q d c l K b m t e B (Common.one_le_succ i) hq hd ho hc ha hr wu
  have norm := norm_from_distance_same (le_refl one)
    (distance_radius_mono_den (le_refl one) du (distance_symmetric _ _ _ _ du close)) base
  have hbm : Γ ⊢[PRAAx] le one (b+m) := le_trans hb (le_add_right b m)
  have factor : Γ ⊢[PRAAx] bounded R one one :=
    bounded_radius_mono _ _ _ _ _ hbm (le_refl one)
      (le_congr (Common.mul_one_right b).eqSymm (one_mul _).eqSymm (le_add_right b m))
      (radius_bounded _ _ hbm)
  exact bound_congr (observed_row_at q d c l K b m i).eqSymm (by ipra_ring) (.eqRefl one)
    (bounded_product_one factor norm)

/-- The bound depends only on the cutoff cap and not on the actual
harmonic, phase, or root implementation stages. -/
theorem observed_mean_bound (q d c l K b m X C e : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (hX : Γ ⊢[PRAAx] le X C)
    (hq : Γ ⊢[PRAAx] le one q) (hd : Γ ⊢[PRAAx] Primes.prime d)
    (ho : Γ ⊢[PRAAx] par d ≐ one) (hc : Γ ⊢[PRAAx] gcd q d ≐ one)
    (ha : Γ ⊢[PRAAx] le (twistPhaseClock d e) c)
    (hr : Γ ⊢[PRAAx] le (phasePrecisionFloor (relativeColumnPrecision q e)) c) :
    Γ ⊢[PRAAx] bounded (qmul (radiusPoint b (b+m)) (observedMean q d c l K b m X)) (C*observedCap C) one := by
  let y := observedInput q d c l K b m
  let J := observedCap C
  have rows : Γ ⊢[PRAAx] termsDistance observedRows constantBody X y qzero J one := by
    refine .allI (.impI ?_)
    let i : PTm (n+1) := var 0
    let Δ := lt i (Syn.shift X) :: Γ.map Fm.shift
    have hi : Δ ⊢[PRAAx] lt i (Syn.shift X) := Prf.hyp0
    have hb' : Δ ⊢[PRAAx] le one (Syn.shift b) := (Order.shift_one_le hb).wk
    have hX' : Δ ⊢[PRAAx] le (Syn.shift X) (Syn.shift C) := (Order.shift_le hX).wk
    have hq' : Δ ⊢[PRAAx] le one (Syn.shift q) := (Order.shift_one_le hq).wk
    have ho' : Δ ⊢[PRAAx] par (Syn.shift d) ≐ one := by
      simpa only [Δ,Syn.shift,Fm.shift,Fm.subst_eq,par,subst_ap1,PTm.subst_succ,PTm.subst_zero,one]
        using ho.shift.wk (ψ := lt i (Syn.shift X))
    have hr' : Δ ⊢[PRAAx] le (phasePrecisionFloor (relativeColumnPrecision (Syn.shift q) (Syn.shift e)))
        (Syn.shift c) := by
      simpa only [Δ,Syn.shift,Fm.shift,subst_le,subst_phasePrecisionFloor,subst_relativeColumnPrecision]
        using hr.shift.wk (ψ := lt i (Syn.shift X))
    have prime := (LeanProofs.IPRA.AnalyticNumberTheory.Fermat.prime_shift hd).wk (ψ := lt i (Syn.shift X))
    have coprime := (Gcd.shift_coprime hc).wk (ψ := lt i (Syn.shift X))
    have phase : Δ ⊢[PRAAx] le (Syn.shift (twistPhaseClock d e)) (Syn.shift c) := by
      simpa only [Δ,Fm.shift,Syn.shift,subst_le] using ha.shift.wk (ψ := lt i (Syn.shift X))
    rw [shift_twist_phase] at phase
    have t : Δ ⊢[PRAAx] le (succ i) (unit (binaryLength (Syn.shift C))) :=
      le_trans (le_trans hi hX') (binary_length_correct (Syn.shift C)).andE₁
    have near := observed_row_bound (Γ := Δ) (Syn.shift q) (Syn.shift d) (Syn.shift c) (Syn.shift l)
      (Syn.shift K) (Syn.shift b) (Syn.shift m) i (binaryLength (Syn.shift C)) (Syn.shift e)
      hb' t hq' prime ho' coprime phase hr'
    change Δ ⊢[PRAAx] GaussianRationalMetric.distanceBounded (inst2 observedRows i (Syn.shift y))
      (inst2 constantBody i (Syn.shift qzero)) (Syn.shift J) (Syn.shift (one : PTm n))
    rw [show Syn.shift y = observedInput (Syn.shift q) (Syn.shift d) (Syn.shift c) (Syn.shift l)
      (Syn.shift K) (Syn.shift b) (Syn.shift m) from shift_observed_input q d c l K b m,
      show Syn.shift J = observedCap (Syn.shift C) from shift_observedCap C]
    have zeroRead : Syn.shift (qzero : PTm n) = qzero := subst_qzero _
    have oneRead : Syn.shift (one : PTm n) = one := by
      simp only [Syn.shift,PTm.subst_succ,PTm.subst_zero,one]
    rw [zeroRead,oneRead,constant_entry]
    exact (distance_zero_iff _ _ _ (le_refl one)).iffMpr near
  let B := radiusPoint b (b+m)
  let M := meanFactor q
  let f := weightedBody weightBody
  let z := parameters q d c (weightData l K (b+m) b)
  have read : Γ ⊢[PRAAx] sum observedRows X y ≐ qmul B (observedMean q d c l K b m X) :=
    (sum_multiply f (qmul B M) X z).eqTrans (qmul_associative B M (sum f X z))
  have zeroSum := (constant_sum (Γ := Γ) (qzero : PTm n) X).eqTrans (scale_zero_value X)
  have near := sum_distance observedRows constantBody X y qzero J one (le_refl one) rows
  have norm := (distance_zero_iff _ _ _ (le_refl one)).iffMp
    (distance_congr read zeroSum (.eqRefl _) (.eqRefl _) near)
  exact bounded_radius_mono_one (mul_le_mul_right J hX) norm

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderRationalObservedBound
