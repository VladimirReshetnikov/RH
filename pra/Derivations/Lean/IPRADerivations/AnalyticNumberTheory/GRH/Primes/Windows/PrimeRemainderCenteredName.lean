import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderCenteredTransform
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderRealMeanName
import IPRADerivations.Analysis.Names.Order.GaussianFastValueCut

/-! The centered divided difference of the original independent mean and
center observations, as given by a single fast Gaussian name at each
positive cubic-mesh rate. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderCenteredName

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive subst_unit)
open GaussianEuclideanDistanceName (pointCN subst_pointCN)
open GaussianExponentialReference (dyadic_rescale)
open GaussianNameEquivalence (point_at)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_symmetric distance_triangle_same)
open GaussianRationalMetric (distanceBounded subst_distanceBounded)
open GaussianRootSchedule (binaryLength binary_length_correct)
open PrimeRemainderCenterCofinality (centerClock)
open PrimeRemainderCenterObservation (center)
open PrimeRemainderCenteredTransform (distance_at_rate rate transform subst_rate subst_transform)
open PrimeRemainderPrincipalRealLogDerivative (collarScale quotientClock)
open PrimeRemainderRealMean (observation rowPrecision)
open PrimeRemainderTwistOrdinal (table)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def cube (a : PTm n) : PTm n := pw a (num 3)

def loss (a : PTm n) : PTm n := two*cube a

def data (q d J a : PTm n) : PTm n := pairT (pairT q d) (pairT J a)

ipra_subst cube
ipra_subst loss
ipra_subst data

def raw (s q d J a : PTm n) : PTm n :=
  transform
    (ap2 PrimeRemainderRealMeanName.nameF s (PrimeRemainderRealMeanName.data q d J (cube a) one))
    (ap2 PrimeRemainderCenterName.nameF s (PrimeRemainderCenterName.data q d J)) (rate a)

ipra_subst raw [PrimeRemainderRealMeanName.subst_data, PrimeRemainderCenterName.subst_data]

private def packed (s x : PTm n) : PTm n :=
  raw s (fstT (fstT x)) (sndT (fstT x)) (fstT (sndT x)) (sndT (sndT x))

ipra_subst packed

def rawF : PR 2 := PTm.toPR (packed (var 0) (var 1))

theorem raw_at (s q d J a : PTm n) : Γ ⊢[PRAAx] ap2 rawF s (data q d J a) ≐ raw s q d J a := by
  let x := data q d J a
  have run : Γ ⊢[PRAAx] ap2 rawF s x ≐ packed s x := by
    simpa only [rawF,ap2,subst_packed,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one] using
      toPR_eq (Γ := Γ) (packed (var 0) (var 1) : PTm 2) ![s,x]
  have left : Γ ⊢[PRAAx] fstT x ≐ pairT q d := fst_pair _ _
  have right : Γ ⊢[PRAAx] sndT x ≐ pairT J a := snd_pair _ _
  refine run.eqTrans ?_
  unfold packed
  ipra_congr (raw (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
    with [.eqRefl s, (congrFst left).eqTrans (fst_pair q d), (congrSnd left).eqTrans (snd_pair q d),
      (congrFst right).eqTrans (fst_pair J a), (congrSnd right).eqTrans (snd_pair J a)] using [subst_raw]

private theorem raw_distance (s t q d J a : PTm n)
    (ha : Γ ⊢[PRAAx] le one a)
    (hg : Γ ⊢[PRAAx] pointCN PrimeRemainderRealMeanName.nameF (PrimeRemainderRealMeanName.data q d J (cube a) one))
    (hc : Γ ⊢[PRAAx] pointCN PrimeRemainderCenterName.nameF (PrimeRemainderCenterName.data q d J)) :
    Γ ⊢[PRAAx] distanceBounded (ap2 rawF s (data q d J a)) (ap2 rawF t (data q d J a))
      (loss a*(unit s+unit t)) (unit s*unit t) := by
  have near := distance_at_rate ha (GaussianRationalHorner.positive_product _ _ (unit_positive s) (unit_positive t))
    (point_at _ _ s t hg) (point_at _ _ s t hc)
  exact distance_congr (raw_at s q d J a).eqSymm (raw_at t q d J a).eqSymm
    (by unfold loss cube; ipra_ring) (.eqRefl _) near

theorem raw_regular (q d J a : PTm n)
    (h : Γ ⊢[PRAAx] PrimeRemainderCenterName.source q d)
    (ha : Γ ⊢[PRAAx] le one a) (hcollar : Γ ⊢[PRAAx] le (collarScale q J) (cube a)) :
    Γ ⊢[PRAAx] GaussianFastValueCut.regular rawF (loss a) (data q d J a) := by
  let sh (x : PTm n) := Syn.shift (Syn.shift x)
  let Δ := (Γ.map Fm.shift).map Fm.shift
  have mean := PrimeRemainderRealMeanName.name_pointCN q d J (cube a) one
    (PrimeRemainderRealMeanName.reciprocal_source q d J (cube a) h hcollar)
  have cn := PrimeRemainderCenterName.name_pointCN q d J h
  have mean' : Δ ⊢[PRAAx] pointCN PrimeRemainderRealMeanName.nameF
      (PrimeRemainderRealMeanName.data (sh q) (sh d) (sh J) (cube (sh a)) one) := by
    simpa only [Δ,sh,Fm.shift,Syn.shift,subst_pointCN,PrimeRemainderRealMeanName.subst_data,
      subst_cube,one,PTm.subst_zero,PTm.subst_succ] using mean.shift.shift
  have cn' : Δ ⊢[PRAAx] pointCN PrimeRemainderCenterName.nameF (PrimeRemainderCenterName.data (sh q) (sh d) (sh J)) := by
    simpa only [Δ,sh,Fm.shift,Syn.shift,subst_pointCN,PrimeRemainderCenterName.subst_data] using cn.shift.shift
  refine .allI (.allI ?_)
  simpa only [GaussianFastValueCut.regular,sh,Syn.shift,subst_data,subst_loss,Δ] using
    raw_distance (var 1) (var 0) (sh q) (sh d) (sh J) (sh a) (Order.shift_one_le (Order.shift_one_le ha)) mean' cn'

def nameF : PR 2 := GaussianFastValueCut.nameF rawF

def nameData (q d J a : PTm n) : PTm n := GaussianFastValueCut.nameData (loss a) (data q d J a)

theorem point_name (q d J a : PTm n)
    (h : Γ ⊢[PRAAx] PrimeRemainderCenterName.source q d)
    (ha : Γ ⊢[PRAAx] le one a) (hcollar : Γ ⊢[PRAAx] le (collarScale q J) (cube a)) :
    Γ ⊢[PRAAx] pointCN nameF (nameData q d J a) :=
  GaussianFastValueCut.name_fast rawF (loss a) (data q d J a) (raw_regular q d J a h ha hcollar)

def observationPrecision (r a : PTm n) : PTm n := r+binaryLength (loss a)

/-- All three clocks refer to the original finite observations. -/
theorem observation_against_name (r s t u k q d J a : PTm n)
    (h : Γ ⊢[PRAAx] PrimeRemainderCenterName.source q d)
    (ha : Γ ⊢[PRAAx] le one a) (hcollar : Γ ⊢[PRAAx] le (collarScale q J) (cube a))
    (hrs : Γ ⊢[PRAAx] le r s)
    (ht : Γ ⊢[PRAAx] le (rowPrecision (observationPrecision r a) q) t)
    (hu : Γ ⊢[PRAAx] le
      (quotientClock (rowPrecision (observationPrecision r a) q) q J (cube a+one) (cube a)) u)
    (hk : Γ ⊢[PRAAx] le (centerClock (observationPrecision r a) q J) k) :
    Γ ⊢[PRAAx] distanceBounded
      (transform (observation t u q d J (cube a) one) (center k q d J (table q d)) (rate a))
      (ap2 nameF s (nameData q d J a)) one (unit r) := by
  let p := observationPrecision r a
  let S := GaussianFastValueCut.exponent (loss a) s
  let X := data q d J a
  let T := transform (observation t u q d J (cube a) one) (center k q d J (table q d)) (rate a)
  have hpS : Γ ⊢[PRAAx] le p S := add_le_add₂ hrs (le_of_eq_add (d := two) (.eqRefl _))
  have mean := PrimeRemainderRealMeanName.observation_against_name p S t u q d J (cube a) one
    (PrimeRemainderRealMeanName.reciprocal_source q d J (cube a) h hcollar) hpS ht hu
  have cn := PrimeRemainderCenterName.observation_against_name p S k q d J h hpS hk
  have near : Γ ⊢[PRAAx] distanceBounded T (ap2 rawF S X) (loss a) (unit p) :=
    distance_congr (.eqRefl _) (raw_at S q d J a).eqSymm (by unfold loss cube; ipra_ring) (.eqRefl _)
      (distance_at_rate ha (unit_positive p) mean cn)
  have dyadic := dyadic_rescale ((binary_length_correct (loss a)).andE₁) (le_refl p) near
  have recoded : Γ ⊢[PRAAx] distanceBounded (ap2 rawF S X)
      (GaussianFastValueCut.recode (ap2 rawF S X)) zero (unit r) :=
    distance_radius_mono _ _ zero one zero (unit r) (le_refl _) (unit_positive r)
    (le_of_eq_add (d := zero) (by ipra_ring))
    (distance_symmetric _ _ _ _ (le_refl one) (GaussianFastValueCut.recode_distance (ap2 rawF S X)))
  exact distance_congr (.eqRefl _) (GaussianFastValueCut.name_at rawF (loss a) X s).eqSymm
    (add_zero one) (.eqRefl _)
    (distance_triangle_same _ _ _ _ _ _ (unit_positive r) dyadic recoded)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderCenteredName
