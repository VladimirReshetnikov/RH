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
open PrimeRemainderCenteredTransform (distance_at_positive_node rate rateAt transform subst_rateAt subst_transform)
open PrimeRemainderPrincipalRealLogDerivative (collarScale poleDenominator quotientClock)
open PrimeRemainderRealMean (observation rowPrecision)
open PrimeRemainderTwistOrdinal (table)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def cube (a : PTm n) : PTm n := pw a (num 3)

def loss (a : PTm n) : PTm n := two*cube a

def nodeData (q d J a g : PTm n) : PTm n := pairT (pairT q d) (pairT J (pairT a g))

def data (q d J a : PTm n) : PTm n := nodeData q d J a one

ipra_subst cube
ipra_subst loss
ipra_subst nodeData
ipra_subst data

def rawNode (s q d J a g : PTm n) : PTm n :=
  transform
    (ap2 PrimeRemainderRealMeanName.nameF s (PrimeRemainderRealMeanName.data q d J (cube a) g))
    (ap2 PrimeRemainderCenterName.nameF s (PrimeRemainderCenterName.data q d J)) (rateAt a g)

def raw (s q d J a : PTm n) : PTm n := rawNode s q d J a one

ipra_subst rawNode [PrimeRemainderRealMeanName.subst_data, PrimeRemainderCenterName.subst_data]
ipra_subst raw

private def packed (s x : PTm n) : PTm n :=
  let qd := fstT x
  let rest := sndT x
  let ag := sndT rest
  rawNode s (fstT qd) (sndT qd) (fstT rest) (fstT ag) (sndT ag)

ipra_subst packed

def rawF : PR 2 := PTm.toPR (packed (var 0) (var 1))

theorem raw_node_at (s q d J a g : PTm n) : Γ ⊢[PRAAx] ap2 rawF s (nodeData q d J a g) ≐ rawNode s q d J a g := by
  let x := nodeData q d J a g
  have run : Γ ⊢[PRAAx] ap2 rawF s x ≐ packed s x := by
    simpa only [rawF,ap2,subst_packed,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one] using
      toPR_eq (Γ := Γ) (packed (var 0) (var 1) : PTm 2) ![s,x]
  have left : Γ ⊢[PRAAx] fstT x ≐ pairT q d := fst_pair _ _
  have right : Γ ⊢[PRAAx] sndT x ≐ pairT J (pairT a g) := snd_pair _ _
  have ag := (congrSnd right).eqTrans (snd_pair (Γ := Γ) J (pairT a g))
  refine run.eqTrans ?_
  unfold packed
  ipra_congr (rawNode (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) : PTm 6)
    with [.eqRefl s, (congrFst left).eqTrans (fst_pair q d), (congrSnd left).eqTrans (snd_pair q d),
      (congrFst right).eqTrans (fst_pair J _), (congrFst ag).eqTrans (fst_pair a g),
      (congrSnd ag).eqTrans (snd_pair a g)] using [subst_rawNode]

theorem raw_at (s q d J a : PTm n) : Γ ⊢[PRAAx] ap2 rawF s (data q d J a) ≐ raw s q d J a :=
  raw_node_at s q d J a one

private theorem raw_distance (s t q d J a g : PTm n)
    (ha : Γ ⊢[PRAAx] le one a) (hg : Γ ⊢[PRAAx] le one g)
    (hm : Γ ⊢[PRAAx] pointCN PrimeRemainderRealMeanName.nameF (PrimeRemainderRealMeanName.data q d J (cube a) g))
    (hc : Γ ⊢[PRAAx] pointCN PrimeRemainderCenterName.nameF (PrimeRemainderCenterName.data q d J)) :
    Γ ⊢[PRAAx] distanceBounded (ap2 rawF s (nodeData q d J a g)) (ap2 rawF t (nodeData q d J a g))
      (loss a*(unit s+unit t)) (unit s*unit t) := by
  have near := distance_at_positive_node ha hg
    (GaussianRationalHorner.positive_product _ _ (unit_positive s) (unit_positive t))
    (point_at _ _ s t hm) (point_at _ _ s t hc)
  exact distance_congr (raw_node_at s q d J a g).eqSymm (raw_node_at t q d J a g).eqSymm
    (by unfold loss cube; ipra_ring) (.eqRefl _) near

/-- A positive node inside the original pole collar satisfies the full
mean-source guard, with the same denominator as the first cubic node. -/
theorem node_source (q d J a g : PTm n)
    (h : Γ ⊢[PRAAx] PrimeRemainderCenterName.source q d)
    (ha : Γ ⊢[PRAAx] le one a) (hg : Γ ⊢[PRAAx] le one g)
    (hcollar : Γ ⊢[PRAAx] le (collarScale q J*g) (cube a)) :
    Γ ⊢[PRAAx] PrimeRemainderRealMeanName.source q d J (cube a) g := by
  let B := cube a
  have hB : Γ ⊢[PRAAx] le one B := pw_one_le ha (num 3)
  have hP : Γ ⊢[PRAAx] le one (poleDenominator q) :=
    Common.one_le_mul _ _ (Common.one_le_succ (num 7)) h.andE₁
  have hS : Γ ⊢[PRAAx] le one (collarScale q J) :=
    Common.one_le_mul _ _ hP (Common.one_le_succ _)
  have hgB : Γ ⊢[PRAAx] le g B :=
    le_trans (le_congr (one_mul g) (.eqRefl _)
      (AnalyticNumberTheory.PhiLower.le_mul_mono hS (le_refl g))) hcollar
  have h3 : Γ ⊢[PRAAx] le (B+g) (num 3*B) :=
    le_trans (add_le_add_left B hgB) (le_of_eq_add (d := B) (by ipra_ring))
  exact .andI h (.andI hB (.andI hg (.andI h3 hcollar)))

theorem raw_node_regular (q d J a g : PTm n)
    (ha : Γ ⊢[PRAAx] le one a) (h : Γ ⊢[PRAAx] PrimeRemainderRealMeanName.source q d J (cube a) g) :
    Γ ⊢[PRAAx] GaussianFastValueCut.regular rawF (loss a) (nodeData q d J a g) := by
  let sh (x : PTm n) := Syn.shift (Syn.shift x)
  let Δ := (Γ.map Fm.shift).map Fm.shift
  have mean := PrimeRemainderRealMeanName.name_pointCN q d J (cube a) g h
  have cn := PrimeRemainderCenterName.name_pointCN q d J h.andE₁
  have mean' : Δ ⊢[PRAAx] pointCN PrimeRemainderRealMeanName.nameF
      (PrimeRemainderRealMeanName.data (sh q) (sh d) (sh J) (cube (sh a)) (sh g)) := by
    simpa only [Δ,sh,Fm.shift,Syn.shift,subst_pointCN,PrimeRemainderRealMeanName.subst_data,
      subst_cube] using mean.shift.shift
  have cn' : Δ ⊢[PRAAx] pointCN PrimeRemainderCenterName.nameF (PrimeRemainderCenterName.data (sh q) (sh d) (sh J)) := by
    simpa only [Δ,sh,Fm.shift,Syn.shift,subst_pointCN,PrimeRemainderCenterName.subst_data] using cn.shift.shift
  have hg : Γ ⊢[PRAAx] le one g := h.andE₂.andE₂.andE₁
  refine .allI (.allI ?_)
  simpa only [GaussianFastValueCut.regular,sh,Syn.shift,subst_nodeData,subst_loss,Δ] using
    raw_distance (var 1) (var 0) (sh q) (sh d) (sh J) (sh a) (sh g)
      (Order.shift_one_le (Order.shift_one_le ha)) (Order.shift_one_le (Order.shift_one_le hg)) mean' cn'

theorem raw_regular (q d J a : PTm n)
    (h : Γ ⊢[PRAAx] PrimeRemainderCenterName.source q d)
    (ha : Γ ⊢[PRAAx] le one a) (hcollar : Γ ⊢[PRAAx] le (collarScale q J) (cube a)) :
    Γ ⊢[PRAAx] GaussianFastValueCut.regular rawF (loss a) (data q d J a) :=
  raw_node_regular q d J a one ha (PrimeRemainderRealMeanName.reciprocal_source q d J (cube a) h hcollar)

def nameF : PR 2 := GaussianFastValueCut.nameF rawF

def nodeNameData (q d J a g : PTm n) : PTm n :=
  GaussianFastValueCut.nameData (loss a) (nodeData q d J a g)

def nameData (q d J a : PTm n) : PTm n := nodeNameData q d J a one

theorem point_node_name (q d J a g : PTm n) (ha : Γ ⊢[PRAAx] le one a)
    (h : Γ ⊢[PRAAx] PrimeRemainderRealMeanName.source q d J (cube a) g) :
    Γ ⊢[PRAAx] pointCN nameF (nodeNameData q d J a g) :=
  GaussianFastValueCut.name_fast rawF (loss a) (nodeData q d J a g) (raw_node_regular q d J a g ha h)

theorem point_name (q d J a : PTm n)
    (h : Γ ⊢[PRAAx] PrimeRemainderCenterName.source q d)
    (ha : Γ ⊢[PRAAx] le one a) (hcollar : Γ ⊢[PRAAx] le (collarScale q J) (cube a)) :
    Γ ⊢[PRAAx] pointCN nameF (nameData q d J a) :=
  point_node_name q d J a one ha (PrimeRemainderRealMeanName.reciprocal_source q d J (cube a) h hcollar)

def observationPrecision (r a : PTm n) : PTm n := r+binaryLength (loss a)

/-- Insert two independently certified observations at the internally
computed precision of the centered name. -/
theorem against_components (r s q d J a g M C : PTm n)
    (ha : Γ ⊢[PRAAx] le one a) (hg : Γ ⊢[PRAAx] le one g)
    (mean : Γ ⊢[PRAAx] distanceBounded M
      (ap2 PrimeRemainderRealMeanName.nameF (GaussianFastValueCut.exponent (loss a) s)
        (PrimeRemainderRealMeanName.data q d J (cube a) g)) one (unit (observationPrecision r a)))
    (cn : Γ ⊢[PRAAx] distanceBounded C
      (ap2 PrimeRemainderCenterName.nameF (GaussianFastValueCut.exponent (loss a) s)
        (PrimeRemainderCenterName.data q d J)) one (unit (observationPrecision r a))) :
    Γ ⊢[PRAAx] distanceBounded (transform M C (rateAt a g))
      (ap2 nameF s (nodeNameData q d J a g)) one (unit r) := by
  let p := observationPrecision r a
  let S := GaussianFastValueCut.exponent (loss a) s
  let X := nodeData q d J a g
  let T := transform M C (rateAt a g)
  have near : Γ ⊢[PRAAx] distanceBounded T (ap2 rawF S X) (loss a) (unit p) :=
    distance_congr (.eqRefl _) (raw_node_at S q d J a g).eqSymm (by unfold loss cube; ipra_ring) (.eqRefl _)
      (distance_at_positive_node ha hg (unit_positive p) mean cn)
  have dyadic := dyadic_rescale ((binary_length_correct (loss a)).andE₁) (le_refl p) near
  have recoded : Γ ⊢[PRAAx] distanceBounded (ap2 rawF S X)
      (GaussianFastValueCut.recode (ap2 rawF S X)) zero (unit r) :=
    distance_radius_mono _ _ zero one zero (unit r) (le_refl _) (unit_positive r)
    (le_of_eq_add (d := zero) (by ipra_ring))
    (distance_symmetric _ _ _ _ (le_refl one) (GaussianFastValueCut.recode_distance (ap2 rawF S X)))
  exact distance_congr (.eqRefl _) (GaussianFastValueCut.name_at rawF (loss a) X s).eqSymm
    (add_zero one) (.eqRefl _)
    (distance_triangle_same _ _ _ _ _ _ (unit_positive r) dyadic recoded)

/-- All three clocks refer to the original finite observations. -/
theorem observation_against_node_name (r s t u k q d J a g : PTm n)
    (ha : Γ ⊢[PRAAx] le one a) (h : Γ ⊢[PRAAx] PrimeRemainderRealMeanName.source q d J (cube a) g)
    (hrs : Γ ⊢[PRAAx] le r s)
    (ht : Γ ⊢[PRAAx] le (rowPrecision (observationPrecision r a) q) t)
    (hu : Γ ⊢[PRAAx] le
      (quotientClock (rowPrecision (observationPrecision r a) q) q J (cube a+g) (cube a)) u)
    (hk : Γ ⊢[PRAAx] le (centerClock (observationPrecision r a) q J) k) :
    Γ ⊢[PRAAx] distanceBounded
      (transform (observation t u q d J (cube a) g) (center k q d J (table q d)) (rateAt a g))
      (ap2 nameF s (nodeNameData q d J a g)) one (unit r) := by
  let p := observationPrecision r a
  let S := GaussianFastValueCut.exponent (loss a) s
  have hpS : Γ ⊢[PRAAx] le p S := add_le_add₂ hrs (le_of_eq_add (d := two) (.eqRefl _))
  have mean := PrimeRemainderRealMeanName.observation_against_name p S t u q d J (cube a) g
    h hpS ht hu
  have cn := PrimeRemainderCenterName.observation_against_name p S k q d J h.andE₁ hpS hk
  exact against_components r s q d J a g _ _ ha h.andE₂.andE₂.andE₁ mean cn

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
      (ap2 nameF s (nameData q d J a)) one (unit r) :=
  observation_against_node_name r s t u k q d J a one ha
    (PrimeRemainderRealMeanName.reciprocal_source q d J (cube a) h hcollar) hrs ht hu hk

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderCenteredName
