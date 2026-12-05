import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderCenterCofinality

/-! A regular Gaussian name whose observations are the original
normalized prime-window center. -/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 740000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderCenterName

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (subst_sequence)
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
open PrimeRemainderCenterClock (subst_comparison_clock)
open PrimeRemainderCenterCofinality (centerClock centers_at_precision)
open PrimeRemainderCenterObservation (center)
open PrimeRemainderTwistOrdinal (table)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def source (q d : PTm n) : Fm PTm n :=
  le one q ⋏ Primes.prime d ⋏ (par d ≐ one) ⋏ (gcd q d ≐ one)

private theorem source_shift {q d : PTm n} (h : Γ ⊢[PRAAx] source q d) :
    Γ.map Fm.shift ⊢[PRAAx] source (Syn.shift q) (Syn.shift d) :=
  .andI (LeanProofs.IPRA.Order.shift_one_le h.andE₁)
    (.andI (AnalyticNumberTheory.Fermat.prime_shift h.andE₂.andE₁)
      (.andI (qc_shift_odd h.andE₂.andE₂.andE₁) (Gcd.shift_coprime h.andE₂.andE₂.andE₂)))

private theorem subst_center_clock {m : ℕ} (σ : Fin n → PTm m) (s q J : PTm n) :
    Syn.subst σ (centerClock s q J) = centerClock (Syn.subst σ s) (Syn.subst σ q) (Syn.subst σ J) := by
  simp only [centerClock,subst_comparison_clock,subst_binaryLength,subst_count,PTm.subst_succ,
    PTm.subst_add,PTm.subst_mul,PTm.subst_zero,one,two]

private def clockBody : PTm 2 :=
  centerClock (var 0) (fstT (var 1)) (sndT (var 1))

/-- One observation pays all earlier requested center precisions. -/
def clock (s q J : PTm n) : PTm n := ap2 (sumF clockBody) (succ s) (pairT q J)

ipra_subst clock [subst_ap2,subst_pairT,PTm.subst_succ]

private theorem clock_pays (r s q J : PTm n) (h : Γ ⊢[PRAAx] le r s) :
    Γ ⊢[PRAAx] le (centerClock r q J) (clock s q J) := by
  have atRow : Γ ⊢[PRAAx] inst2 clockBody r (pairT q J) ≐ centerClock r q J := by
    simp only [clockBody,inst2,subst_center_clock,subst_fstT,subst_sndT,Syn.subst_var,
      Matrix.cons_val_zero,Matrix.cons_val_one]
    ipra_congr (centerClock (var 0) (var 1) (var 2) : PTm 3)
      with [.eqRefl r, fst_pair q J, snd_pair q J] using [subst_center_clock]
  exact le_congr atRow (.eqRefl _)
    (sum_term_le clockBody (x := pairT q J) (LeanProofs.IPRA.Order.lt_succ_of_le h))

def sample (s q d J : PTm n) : PTm n := center (clock s q J) q d J (table q d)

private theorem subst_sample {m : ℕ} (σ : Fin n → PTm m) (s q d J : PTm n) :
    Syn.subst σ (sample s q d J) = sample (Syn.subst σ s) (Syn.subst σ q) (Syn.subst σ d) (Syn.subst σ J) := by
  simp only [sample,center,table,subst_clock,subst_sequence,subst_quotient,subst_qsub,subst_qone,
    subst_sum,subst_pairT,subst_count,PTm.subst_succ,StandardGaussianFiniteFolds.naturalPoint,
    GaussianRationalHorner.subst_ofGaussian,ComplexLogarithmRemainder.subst_code,ZT.subst,ZT.ofNat,
    one,PTm.subst_zero,phi,subst_ap2]

private theorem later_sample (r s q d J : PTm n)
    (h : Γ ⊢[PRAAx] source q d) (hrs : Γ ⊢[PRAAx] le r s) :
    Γ ⊢[PRAAx] distanceBounded (sample s q d J) (sample r q d J) one (unit r) :=
  centers_at_precision r q d J _ _ h.andE₁ h.andE₂.andE₁ h.andE₂.andE₂.andE₁ h.andE₂.andE₂.andE₂
    (clock_pays r s q J hrs) (clock_pays r r q J (le_refl _))

def data (q d J : PTm n) : PTm n := pairT q (pairT d J)

ipra_subst data [subst_pairT]

private def packed (s x : PTm n) : PTm n := sample s (fstT x) (fstT (sndT x)) (sndT (sndT x))

ipra_subst packed [subst_sample,subst_fstT,subst_sndT]

/-- The name evaluates the original normalized center at its computed
observation clock, with no additional choice of character ordinals. -/
def nameF : PR 2 := PTm.toPR (packed (var 0) (var 1))

theorem sample_at (s q d J : PTm n) :
    Γ ⊢[PRAAx] ap2 nameF s (data q d J) ≐ sample s q d J := by
  let x := data q d J
  have run : Γ ⊢[PRAAx] ap2 nameF s x ≐ packed s x := by
    simpa only [nameF,ap2,subst_packed,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one] using
      toPR_eq (Γ := Γ) (packed (var 0) (var 1) : PTm 2) ![s,x]
  have head : Γ ⊢[PRAAx] fstT x ≐ q := fst_pair q (pairT d J)
  have tail : Γ ⊢[PRAAx] sndT x ≐ pairT d J := snd_pair q (pairT d J)
  have read : Γ ⊢[PRAAx] packed s x ≐ sample s q d J := by
    unfold packed
    ipra_congr (sample (var 0) (var 1) (var 2) (var 3) : PTm 4) with
      [.eqRefl s,head,(congrFst tail).eqTrans (fst_pair d J),
       (congrSnd tail).eqTrans (snd_pair d J)] using [subst_sample]
  exact run.eqTrans read

/-- The name agrees with every independently chosen late original
center at the requested precision. -/
theorem observation_against_name (r s t q d J : PTm n)
    (h : Γ ⊢[PRAAx] source q d) (hrs : Γ ⊢[PRAAx] le r s) (ht : Γ ⊢[PRAAx] le (centerClock r q J) t) :
    Γ ⊢[PRAAx] distanceBounded (center t q d J (table q d)) (ap2 nameF s (data q d J)) one (unit r) := by
  have near := centers_at_precision r q d J t (clock s q J) h.andE₁ h.andE₂.andE₁ h.andE₂.andE₂.andE₁
    h.andE₂.andE₂.andE₂ ht (clock_pays r s q J hrs)
  exact distance_congr (.eqRefl _) (sample_at s q d J).eqSymm (.eqRefl _) (.eqRefl _) near

theorem name_pointCN (q d J : PTm n) (h : Γ ⊢[PRAAx] source q d) :
    Γ ⊢[PRAAx] pointCN nameF (data q d J) := by
  let sh (x : PTm n) := Syn.shift (Syn.shift x)
  let Δ := (Γ.map Fm.shift).map Fm.shift
  let s : PTm (n+2) := var 1
  let t : PTm (n+2) := var 0
  have hs : Δ ⊢[PRAAx] source (sh q) (sh d) := source_shift (source_shift h)
  have both := distance_from_later_observations (sample s (sh q) (sh d) (sh J))
    (sample t (sh q) (sh d) (sh J)) s t
    (later_sample s t _ _ _ hs.wk Prf.hyp0)
    (later_sample t s _ _ _ hs.wk Prf.hyp0)
  refine .allI (.allI ?_)
  simpa only [pointCN,s,t,sh,Syn.shift,subst_data,Δ,GaussianEuclideanPointDistance.unit,
    GaussianCoefficientNameBounds.unit] using
    distance_congr (sample_at s (sh q) (sh d) (sh J)).eqSymm (sample_at t (sh q) (sh d) (sh J)).eqSymm
      (.eqRefl _) (.eqRefl _) both

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderCenterName
