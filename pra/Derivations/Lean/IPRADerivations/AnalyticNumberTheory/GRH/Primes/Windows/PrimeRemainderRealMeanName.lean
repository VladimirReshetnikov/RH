import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderRealMean
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderCenterName

/-! A regular Gaussian name for the full original variable rational mean.
The principal report clock pays every earlier requested precision. -/

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderRealMeanName

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open GaussianCoefficientNameBounds (unit)
open GaussianEuclideanDistanceName (pointCN)
open GaussianRationalDistanceOrder (distance_congr distance_from_later_observations)
open GaussianRationalFiniteSum (subst_sum)
open GaussianRationalMetric (distanceBounded subst_qsub)
open GaussianRationalQuotientPerturbation (subst_quotient)
open GaussianRationalReciprocal (subst_qone)
open GaussianRootSchedule (subst_binaryLength)
open GeneratedExponentTables (subst_count)
open PrimeRemainderPrincipalRealLogDerivative (collarScale poleDenominator quotientClock)
open PrimeRemainderRealMean (observation observations_at_precision rowPrecision subst_collar_scale subst_quotient_clock)
open PrimeRemainderRealMeanRows (subst_parameters)

variable {n m : ℕ} {Γ : List (Fm PTm n)}

def source (q d J b g : PTm n) : Fm PTm n :=
  PrimeRemainderCenterName.source q d ⋏ le one b ⋏ le one g ⋏
    le (b+g) (num 3*b) ⋏ le (collarScale q J*g) b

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

private theorem subst_row_precision (σ : Fin n → PTm m) (r q : PTm n) :
    Syn.subst σ (rowPrecision r q) = rowPrecision (Syn.subst σ r) (Syn.subst σ q) := by
  simp only [rowPrecision,PTm.subst_add,PTm.subst_mul,PTm.subst_num,PTm.subst_succ,subst_count,subst_binaryLength]

private def stageAt (s q J b g : PTm n) : PTm n :=
  quotientClock (rowPrecision s q) q J (b+g) b

ipra_subst stageAt [subst_row_precision,subst_quotient_clock]

private def stageData (q J b g : PTm n) : PTm n := pairT (pairT q J) (pairT b g)

ipra_subst stageData [subst_pairT]

private def stageBody : PTm 2 :=
  let x := var 1
  let qJ := fstT x
  let bg := sndT x
  stageAt (var 0) (fstT qJ) (sndT qJ) (fstT bg) (sndT bg)

def reportIndex (s q J b g : PTm n) : PTm n :=
  ap2 (sumF stageBody) (succ s) (stageData q J b g)

ipra_subst reportIndex [subst_ap2,subst_stageData,PTm.subst_succ]

private theorem report_pays (r s q J b g : PTm n) (h : Γ ⊢[PRAAx] le r s) :
    Γ ⊢[PRAAx] le (stageAt r q J b g) (reportIndex s q J b g) := by
  let x := stageData q J b g
  have l : Γ ⊢[PRAAx] fstT x ≐ pairT q J := fst_pair _ _
  have r' : Γ ⊢[PRAAx] sndT x ≐ pairT b g := snd_pair _ _
  have read : Γ ⊢[PRAAx] inst2 stageBody r x ≐ stageAt r q J b g := by
    simp only [stageBody,inst2,subst_stageAt,subst_fstT,subst_sndT,Syn.subst_var,
      Matrix.cons_val_zero,Matrix.cons_val_one]
    ipra_congr (stageAt (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
      with [.eqRefl r,(congrFst l).eqTrans (fst_pair q J),(congrSnd l).eqTrans (snd_pair q J),
        (congrFst r').eqTrans (fst_pair b g),(congrSnd r').eqTrans (snd_pair b g)] using [subst_stageAt]
  exact le_congr read (.eqRefl _) (sum_term_le stageBody (x := x) (Order.lt_succ_of_le h))

def sample (s q d J b g : PTm n) : PTm n :=
  observation (rowPrecision s q) (reportIndex s q J b g) q d J b g

private theorem subst_sample (σ : Fin n → PTm m) (s q d J b g : PTm n) :
    Syn.subst σ (sample s q d J b g) =
      sample (Syn.subst σ s) (Syn.subst σ q) (Syn.subst σ d) (Syn.subst σ J) (Syn.subst σ b) (Syn.subst σ g) := by
  simp only [sample,observation,subst_row_precision,subst_reportIndex,subst_quotient,subst_qsub,subst_qone,
    subst_sum,subst_parameters,subst_count,PTm.subst_succ,StandardGaussianFiniteFolds.naturalPoint,
    GaussianRationalHorner.subst_ofGaussian,ComplexLogarithmRemainder.subst_code,ZT.subst,ZT.ofNat,
    one,PTm.subst_zero,phi,subst_ap2]

def data (q d J b g : PTm n) : PTm n := pairT (pairT q d) (pairT J (pairT b g))

ipra_subst data [subst_pairT]

private def packed (s x : PTm n) : PTm n :=
  let qd := fstT x
  let e := sndT x
  let rate := sndT e
  sample s (fstT qd) (sndT qd) (fstT e) (fstT rate) (sndT rate)

ipra_subst packed [subst_sample,subst_fstT,subst_sndT]

def nameF : PR 2 := PTm.toPR (packed (var 0) (var 1))

theorem sample_at (s q d J b g : PTm n) :
    Γ ⊢[PRAAx] ap2 nameF s (data q d J b g) ≐ sample s q d J b g := by
  let x := data q d J b g
  have run : Γ ⊢[PRAAx] ap2 nameF s x ≐ packed s x := by
    simpa only [nameF,ap2,subst_packed,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one] using
      toPR_eq (Γ := Γ) (packed (var 0) (var 1) : PTm 2) ![s,x]
  have h : Γ ⊢[PRAAx] fstT x ≐ pairT q d := fst_pair _ _
  have t : Γ ⊢[PRAAx] sndT x ≐ pairT J (pairT b g) := snd_pair _ _
  have radius := (congrSnd t).eqTrans (snd_pair (Γ := Γ) J (pairT b g))
  have read : Γ ⊢[PRAAx] packed s x ≐ sample s q d J b g := by
    unfold packed
    ipra_congr (sample (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) : PTm 6)
      with [.eqRefl s,(congrFst h).eqTrans (fst_pair q d),(congrSnd h).eqTrans (snd_pair q d),
        (congrFst t).eqTrans (fst_pair J _),(congrFst radius).eqTrans (fst_pair b g),
        (congrSnd radius).eqTrans (snd_pair b g)] using [subst_sample]
  exact run.eqTrans read

/-- The named observation compares with independent sufficiently late
progression and report observations of the exact full mean. -/
theorem observation_against_name (r s t u q d J b g : PTm n)
    (hs : Γ ⊢[PRAAx] source q d J b g) (hrs : Γ ⊢[PRAAx] le r s)
    (ht : Γ ⊢[PRAAx] le (rowPrecision r q) t)
    (hu : Γ ⊢[PRAAx] le (stageAt r q J b g) u) :
    Γ ⊢[PRAAx] distanceBounded (observation t u q d J b g) (ap2 nameF s (data q d J b g)) one (unit r) := by
  have hC := hs.andE₁
  have cmp := observations_at_precision r t (rowPrecision s q) u (reportIndex s q J b g) q d J b g
    hC.andE₁ hC.andE₂.andE₁ hC.andE₂.andE₂.andE₁ hC.andE₂.andE₂.andE₂
    hs.andE₂.andE₁ hs.andE₂.andE₂.andE₁ hs.andE₂.andE₂.andE₂.andE₁ hs.andE₂.andE₂.andE₂.andE₂
    ht (add_le_add_right _ hrs) hu (report_pays r s q J b g hrs)
  exact distance_congr (.eqRefl _) (sample_at s q d J b g).eqSymm (.eqRefl _) (.eqRefl _) cmp

private theorem later_sample (r s q d J b g : PTm n)
    (hs : Γ ⊢[PRAAx] source q d J b g) (hrs : Γ ⊢[PRAAx] le r s) :
    Γ ⊢[PRAAx] distanceBounded (sample s q d J b g) (sample r q d J b g) one (unit r) :=
  distance_congr (.eqRefl _) (sample_at r q d J b g) (.eqRefl _) (.eqRefl _)
    (observation_against_name r r (rowPrecision s q) (reportIndex s q J b g) q d J b g hs (le_refl _)
      (add_le_add_right _ hrs) (report_pays r s q J b g hrs))

theorem name_pointCN (q d J b g : PTm n) (hs : Γ ⊢[PRAAx] source q d J b g) :
    Γ ⊢[PRAAx] pointCN nameF (data q d J b g) := by
  let sh (x : PTm n) := Syn.shift (Syn.shift x)
  let Δ := (Γ.map Fm.shift).map Fm.shift
  let s : PTm (n+2) := var 1
  let t : PTm (n+2) := var 0
  have h : Δ ⊢[PRAAx] source (sh q) (sh d) (sh J) (sh b) (sh g) := source_shift (source_shift hs)
  have both := distance_from_later_observations (sample s (sh q) (sh d) (sh J) (sh b) (sh g))
    (sample t (sh q) (sh d) (sh J) (sh b) (sh g)) s t
    (later_sample s t _ _ _ _ _ h.wk Prf.hyp0) (later_sample t s _ _ _ _ _ h.wk Prf.hyp0)
  refine .allI (.allI ?_)
  simpa only [pointCN,s,t,sh,Syn.shift,subst_data,Δ,GaussianEuclideanPointDistance.unit,
    GaussianCoefficientNameBounds.unit] using
    distance_congr (sample_at s (sh q) (sh d) (sh J) (sh b) (sh g)).eqSymm
      (sample_at t (sh q) (sh d) (sh J) (sh b) (sh g)).eqSymm (.eqRefl _) (.eqRefl _) both

/-- Positive reciprocal arguments with sufficiently large denominators
automatically satisfy the pole-collar guard. -/
theorem reciprocal_source (q d J b : PTm n) (h : Γ ⊢[PRAAx] PrimeRemainderCenterName.source q d)
    (hb : Γ ⊢[PRAAx] le (collarScale q J) b) :
    Γ ⊢[PRAAx] source q d J b one := by
  have hB : Γ ⊢[PRAAx] le one (poleDenominator q) :=
    Common.one_le_mul _ _ (Common.one_le_succ (num 7)) h.andE₁
  have hp : Γ ⊢[PRAAx] le one (collarScale q J) :=
    Common.one_le_mul _ _ hB (Common.one_le_succ _)
  have hb' := le_trans hp hb
  have near := le_congr (Common.mul_one_right (collarScale q J)).eqSymm (.eqRefl _) hb
  have h3 : Γ ⊢[PRAAx] le (b+one) (num 3*b) :=
    le_trans (add_le_add_left b hb')
      (le_of_eq_add (d := b) (by ipra_ring))
  exact .andI h (.andI hb' (.andI (le_refl _) (.andI h3 near)))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderRealMeanName
