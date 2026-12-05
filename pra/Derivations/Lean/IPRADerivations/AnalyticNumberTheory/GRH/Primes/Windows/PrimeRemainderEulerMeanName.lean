import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderEulerMeanAlignment

/-! The normalized Euler expression is a genuine Gaussian name for the
original mean. Retained progression and principal Euler clocks are set
directly from its requested precision. -/

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderEulerMeanName

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianEuclideanDistanceName (pointCN)
open GaussianNameEquivalence (crossEquivalent diagonalEquivalent diagonal_to_cross)
open GaussianRationalDistanceOrder
  (distance_congr distance_from_later_observations distance_radius_mono distance_symmetric distance_triangle_same)
open GaussianRationalMetric (distanceBounded)
open GaussianRootSchedule (binaryLength)
open PrimeRemainderEulerMeanAlignment (eulerObservation observation_against_euler_mean principalPrecision principalReport)
open PrimeRemainderPrincipalEulerAlignment (eulerPrecision)
open PrimeRemainderPrincipalRealLogDerivative (collarScale quotientClock)
open PrimeRemainderRealMean (rowPrecision subst_collar_scale)
open PrimeRemainderRealMeanName (data source subst_data)

variable {n m : ℕ} {Γ : List (Fm PTm n)}

private def samplePrecision (r : PTm n) : PTm n := succ (succ r)

def sample (r q d b g : PTm n) : PTm n :=
  eulerObservation (rowPrecision (samplePrecision r) q) (principalPrecision (samplePrecision r) q b) q d b g

private theorem subst_sample (σ : Fin n → PTm m) (r q d b g : PTm n) :
    Syn.subst σ (sample r q d b g) =
      sample (Syn.subst σ r) (Syn.subst σ q) (Syn.subst σ d) (Syn.subst σ b) (Syn.subst σ g) := by
  simp only [sample,samplePrecision,rowPrecision,principalPrecision,
    PrincipalRightVaryingMomentProduct.namePrecision,PrincipalRightVaryingMomentProduct.rawCap,
    eulerPrecision,PrimeRemainderPrincipalRatioAlignment.rawFloor,PrimeRemainderPrincipalRealLogDerivative.poleDenominator,
    GaussianDyadicPrefixBounds.subst_capLinear,RetainedVaryingEulerLogTail.subst_mass,RetainedVaryingEulerLogTail.subst_rate,
    eulerObservation,PrimeRemainderEulerMeanRows.strictRightEulerMean,PrimeRemainderEulerMeanRows.retainedRows,
    PrimeRemainderEulerMeanRows.finalTwist,PrimeRemainderEulerMeanRows.poleAndConstant,
    PrimeRemainderRealMeanRows.retained,RetainedEulerLogarithmicDerivative.quotientData,
    GaussianNameArithmetic.subst_multiplyData,GaussianNameReciprocal.subst_nameData,RawCharacterFractionalLogName.subst_data,
    RetainedFractionalNameInverse.witness,RetainedMobiusRightStripLower.denominatorLinear,
    PrimeRemainderRealMeanRows.subst_parameters,PrimeRemainderRealMeanRows.subst_table,
    PrincipalRightVaryingMomentName.subst_input,Foundations.MasterCertificate.subst_entry,
    GaussianRationalMetric.subst_qsub,GaussianRationalHorner.subst_qadd,GaussianRationalReciprocal.subst_qone,
    GaussianRationalQuotientPerturbation.subst_quotient,GaussianDominantPairAlgebra.subst_radiusPoint,
    GaussianRationalFiniteSum.subst_sum,StandardGaussianFiniteFolds.naturalPoint,GaussianRationalHorner.subst_ofGaussian,
    ComplexLogarithmRemainder.subst_code,ZT.subst,ZT.ofNat,GeneratedExponentTables.subst_count,
    GaussianRootSchedule.subst_binaryLength,phi,subst_ap2,one,two,PTm.subst_num,PTm.subst_zero,
    PTm.subst_succ,PTm.subst_add,PTm.subst_mul]

private def packed (r x : PTm n) : PTm n :=
  let qd := fstT x
  let rate := sndT (sndT x)
  sample r (fstT qd) (sndT qd) (fstT rate) (sndT rate)

ipra_subst packed [subst_sample,subst_fstT,subst_sndT]

def nameF : PR 2 := PTm.toPR (packed (var 0) (var 1))

theorem sample_at (r q d J b g : PTm n) :
    Γ ⊢[PRAAx] ap2 nameF r (data q d J b g) ≐ sample r q d b g := by
  let x := data q d J b g
  have run : Γ ⊢[PRAAx] ap2 nameF r x ≐ packed r x := by
    simpa only [nameF,ap2,subst_packed,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one] using
      toPR_eq (Γ := Γ) (packed (var 0) (var 1) : PTm 2) ![r,x]
  have h : Γ ⊢[PRAAx] fstT x ≐ pairT q d := fst_pair _ _
  have t : Γ ⊢[PRAAx] sndT x ≐ pairT J (pairT b g) := snd_pair _ _
  have rate := (congrSnd t).eqTrans (snd_pair (Γ := Γ) J (pairT b g))
  have read : Γ ⊢[PRAAx] packed r x ≐ sample r q d b g := by
    unfold packed
    ipra_congr (sample (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
      with [.eqRefl r,(congrFst h).eqTrans (fst_pair q d),(congrSnd h).eqTrans (snd_pair q d),
        (congrFst rate).eqTrans (fst_pair b g),(congrSnd rate).eqTrans (snd_pair b g)] using [subst_sample]
  exact run.eqTrans read

private theorem successor_mono {r s : PTm n} (h : Γ ⊢[PRAAx] le r s) :
    Γ ⊢[PRAAx] le (succ r) (succ s) :=
  le_congr (succ_eq_add_one r).eqSymm (succ_eq_add_one s).eqSymm (add_le_add_right one h)

private theorem principal_precision_mono (r s q b : PTm n) (h : Γ ⊢[PRAAx] le r s) :
    Γ ⊢[PRAAx] le (principalPrecision r q b) (principalPrecision s q b) :=
  add_le_add_right _ (add_le_add_right _ (successor_mono h))

private theorem source_shift {q d J b g : PTm n} (h : Γ ⊢[PRAAx] source q d J b g) :
    Γ.map Fm.shift ⊢[PRAAx] source (Syn.shift q) (Syn.shift d) (Syn.shift J) (Syn.shift b) (Syn.shift g) := by
  have hC := h.andE₁
  have h3 : Γ.map Fm.shift ⊢[PRAAx] le (Syn.shift b+Syn.shift g) (num 3*Syn.shift b) := by
    simpa only [Syn.shift,PTm.subst_add,PTm.subst_mul,PTm.subst_num] using Order.shift_le h.andE₂.andE₂.andE₂.andE₁
  have near : Γ.map Fm.shift ⊢[PRAAx] le (collarScale (Syn.shift q) (Syn.shift J)*Syn.shift g) (Syn.shift b) := by
    simpa only [Syn.shift,PTm.subst_mul,subst_collar_scale] using Order.shift_le h.andE₂.andE₂.andE₂.andE₂
  exact .andI (.andI (Order.shift_one_le hC.andE₁)
    (.andI (AnalyticNumberTheory.Fermat.prime_shift hC.andE₂.andE₁)
      (.andI (qc_shift_odd hC.andE₂.andE₂.andE₁) (Gcd.shift_coprime hC.andE₂.andE₂.andE₂))))
    (.andI (Order.shift_one_le h.andE₂.andE₁) (.andI (Order.shift_one_le h.andE₂.andE₂.andE₁) (.andI h3 near)))

/-- A common sufficiently late actual report compares the named Euler
sample and the original name at independent observations. -/
private theorem sample_against_original (r s t q d J b g : PTm n)
    (hs : Γ ⊢[PRAAx] source q d J b g)
    (hS : Γ ⊢[PRAAx] le r (samplePrecision s)) (hT : Γ ⊢[PRAAx] le r t) :
    Γ ⊢[PRAAx] distanceBounded (sample s q d b g)
      (ap2 PrimeRemainderRealMeanName.nameF t (data q d J b g)) two (unit r) := by
  let p := samplePrecision s
  let u := principalReport r q J b g+quotientClock (rowPrecision r q) q J (b+g) b
  have euler := observation_against_euler_mean r (rowPrecision p q) (principalPrecision p q b) u q d J b g
    hs (principal_precision_mono r p q b hS) (le_add_right _ _)
  have original := PrimeRemainderRealMeanName.observation_against_name r t (rowPrecision p q) u q d J b g hs hT
    (add_le_add_right _ hS) (le_add_left _ _)
  have hU := unit_positive (Γ := Γ) r
  exact distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _)
    (distance_triangle_same _ _ _ _ _ _ hU (distance_symmetric _ _ _ _ hU euler) original)

private theorem later_sample (r s q d J b g : PTm n)
    (hs : Γ ⊢[PRAAx] source q d J b g) (hrs : Γ ⊢[PRAAx] le r s) :
    Γ ⊢[PRAAx] distanceBounded (sample s q d b g) (sample r q d b g) one (unit r) := by
  let p := samplePrecision r
  have hP : Γ ⊢[PRAAx] le one (unit p) := unit_positive p
  have a := sample_against_original p s p q d J b g hs (successor_mono (successor_mono hrs)) (le_refl _)
  have b' := sample_against_original p r p q d J b g hs (le_refl _) (le_refl _)
  have payment : Γ ⊢[PRAAx] (two+two)*unit r ≐ one*unit p := by
    have h : Γ ⊢[PRAAx] unit p ≐ (unit r*two)*two :=
      (pw_succ two (succ r)).eqTrans (congrMul (pw_succ two r) (.eqRefl _))
    exact (by ipra_ring : Γ ⊢[PRAAx] (two+two)*unit r ≐ (unit r*two)*two).eqTrans
      (h.eqSymm.eqTrans (one_mul _).eqSymm)
  exact distance_radius_mono _ _ _ _ one (unit r) hP (unit_positive r)
    (le_congr payment.eqSymm (.eqRefl _) (le_refl _))
    (distance_triangle_same _ _ _ _ _ _ hP a (distance_symmetric _ _ _ _ hP b'))

theorem name_pointCN (q d J b g : PTm n) (hs : Γ ⊢[PRAAx] source q d J b g) :
    Γ ⊢[PRAAx] pointCN nameF (data q d J b g) := by
  let sh (x : PTm n) := Syn.shift (Syn.shift x)
  let Δ := (Γ.map Fm.shift).map Fm.shift
  let s : PTm (n+2) := var 1
  let t : PTm (n+2) := var 0
  have h : Δ ⊢[PRAAx] source (sh q) (sh d) (sh J) (sh b) (sh g) := source_shift (source_shift hs)
  have both := distance_from_later_observations (sample s (sh q) (sh d) (sh b) (sh g))
    (sample t (sh q) (sh d) (sh b) (sh g)) s t
    (later_sample s t _ _ _ _ _ h.wk Prf.hyp0) (later_sample t s _ _ _ _ _ h.wk Prf.hyp0)
  refine .allI (.allI ?_)
  simpa only [pointCN,s,t,sh,Syn.shift,subst_data,Δ,GaussianEuclideanPointDistance.unit,
    GaussianCoefficientNameBounds.unit] using
    distance_congr (sample_at s (sh q) (sh d) (sh J) (sh b) (sh g)).eqSymm
      (sample_at t (sh q) (sh d) (sh J) (sh b) (sh g)).eqSymm (.eqRefl _) (.eqRefl _) both

/-- The independently sampled Euler and original names have exactly
the same named value over the original rational source. -/
theorem equivalent_to_original (q d J b g : PTm n) (hs : Γ ⊢[PRAAx] source q d J b g) :
    Γ ⊢[PRAAx] crossEquivalent nameF PrimeRemainderRealMeanName.nameF
      (data q d J b g) (data q d J b g) := by
  let x := data q d J b g
  have diagonal : Γ ⊢[PRAAx] diagonalEquivalent nameF PrimeRemainderRealMeanName.nameF x x := by
    refine .allI ?_
    let sh (x : PTm n) := Syn.shift x
    let r : PTm (n+1) := var 0
    have point := sample_against_original r r r (sh q) (sh d) (sh J) (sh b) (sh g)
      (source_shift hs) (le_trans (le_succ_self r) (le_succ_self (succ r))) (le_refl _)
    simpa only [diagonalEquivalent,x,sh,r,Syn.shift,subst_data] using
      distance_congr (sample_at r (sh q) (sh d) (sh J) (sh b) (sh g)).eqSymm
        (.eqRefl _) (.eqRefl _) (.eqRefl _) point
  exact diagonal_to_cross nameF PrimeRemainderRealMeanName.nameF x x (name_pointCN q d J b g hs)
    (PrimeRemainderRealMeanName.name_pointCN q d J b g hs) diagonal

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderEulerMeanName
