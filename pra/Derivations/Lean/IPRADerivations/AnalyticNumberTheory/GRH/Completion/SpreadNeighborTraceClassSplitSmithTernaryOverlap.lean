import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithTernaryCMMass

/-! Count the classes common to two Smith lists and sum the
two-block mass estimates over those classes. -/

set_option autoImplicit false
set_option maxHeartbeats 360000
set_option maxRecDepth 6500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith.Ternary

open_ipra exports
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_congr zabs_scale zabs_tri zabs_neg subst_zabs)
open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm)
open RationalSupMetric (numeratorOf subst_numeratorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)}


open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open GaussianRationalHorner (qmul qadd subst_qmul subst_qadd)
open GaussianRationalMetric (qsub subst_qsub)
open GaussianRationalSyntheticDivision (qmul_congr qadd_congr qsub_congr)
open SpreadCodedKroneckerDeterminant (isIntCell isIntCell_congr integerCells integerRow integerCells_at
  subst_integerCells subst_integerRow subst_isIntCell isIntCell_signed eq_signed_of_isIntCell)
open SpreadMatrixTrace (same row read chain flip pre post assoc subst_same)
open SpreadCodedMatrixAlgebra
open SourceCoefficientReductionSignedScalar (signed signed_add signed_mul signed_neg signed_congr subst_signed)
open SpreadCodedAdaptedNeighbor (integerCells_rightMap)

variable {A B D N X Y U V i j a b : PTm n}
local notation "triple" => signed (num 3) zero
open SpreadNeighborSplitChart (halfRank)
open SpreadNeighborSplitWeak (width)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)

variable {p k q l t : PTm n}

def mark (s e p q i : PTm n) :=
  ap2 (sumF (dB one)) (classCount s e q) (pairT (mate s e p q i) zero)

ipra_subst mark [subst_classCount,subst_mate]

def markF : PTm 2 :=
  let a := fstT (var 1)
  let b := sndT (var 1)
  mark (fstT a) (sndT a) (fstT b) (sndT b) (var 0)

def hits (s e p q : PTm n) :=
  ap2 (sumF markF) (classCount s e p) (matchData s e p q)

theorem mark_at (s e p q i : PTm n) :
    Γ ⊢[PRAAx] inst2 markF i (matchData s e p q) ≐ mark s e p q i := by
  ipra_eval [markF,subst_mark,matchData]

theorem mark_hit (s e : PTm n) (h : Γ ⊢[PRAAx] lt (mate s e p q i) (classCount s e q)) :
    Γ ⊢[PRAAx] mark s e p q i ≐ one := by
  simpa only [mark,inst2,one,PTm.subst_succ,PTm.subst_zero] using sum_delta one (x := zero) h

theorem mark_miss (s e : PTm n) (h : Γ ⊢[PRAAx] le (classCount s e q) (mate s e p q i)) :
    Γ ⊢[PRAAx] mark s e p q i ≐ zero := sum_delta_zero one h

variable (s e : PTm n) (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] prime q)
  (u : Γ ⊢[PRAAx] neg (p ≐ num 3))
include hp hq

theorem base_not_missed (h : Γ ⊢[PRAAx] le (classCount s e q) (mate s e p q i)) :
    Γ ⊢[PRAAx] neg (classIndex s e p zero ≐ i) := by
  have d := rankMate_of_related s e hp hq (zero_le _) (zero_le _) (zero_related s e hp hq)
  have t := lt_congr d.eqSymm (.eqRefl _) (class_complete s e hq (zero_le _)).andE₁
  unfold rankMate at t
  ipra_enter [e'] with [h,t]
  ipra_rw [e'] at t using [subst_mate]
  exact le_lt_absurd _ h t

include u

theorem hit_payment (hi : Γ ⊢[PRAAx] lt i (classCount s e p)) :
    Γ ⊢[PRAAx] le (inst2 markF i (matchData s e p q) * (common s e p * common s e q) +
      eqb (classIndex s e p zero) i * (extra s e p * common s e q))
      (contribution s e p q i * pairSize s e) := by
  ipra_rw [mark_at]
  ipra_cases (lt_or_le (mate s e p q i) (classCount s e q)) as [a,b] with [hp,hq,u,hi]
  · ipra_rw [mark_hit s e a,contribution_hit s e a]
    unfold price
    exact le_congr (by ipra_ring) (by ipra_ring)
      (mul_le_mul_right (common s e q) (class_payment s e hp u hi))
  · ipra_rw [mark_miss s e b, eqb_of_ne (base_not_missed s e hp hq b),zero_mul,zero_mul,zero_add]
    exact zero_le _

theorem cm_overlap :
    Γ ⊢[PRAAx] le ((hits s e p q + pred (size (halfRank s e))) * (common s e p * common s e q))
      (overlap s e p q * pairSize s e) := by
  have a := sum_delta (var 1) (x := extra s e p * common s e q) (class_complete s e hp (zero_le _)).andE₁
  rw [show ∀ (u x : PTm n), inst2 (var 1 : PTm 2) u x = x by simp [inst2]] at a
  refine le_congr ((congrAdd (.eqRefl (hits s e p q * (common s e p * common s e q))) a).eqTrans
    (by unfold extra; ipra_ring)) (.eqRefl _) ?_
  unfold hits overlap
  ipra_sum_lin on (classCount s e p) [hi] with [hp,hq,u] using [subst_prime,subst_classCount,subst_extra,
    subst_common,subst_matchData,subst_classIndex,subst_pairSize]
  rw [inst2_dB,show ∀ (u x : PTm (n+1)), inst2 (var 1 : PTm 2) u x = x by simp [inst2]]
  ipra_rw [fst_pair,snd_pair]
  exact hit_payment _ _ hp hq u hi

#print axioms mark_at
#print axioms mark_hit
#print axioms mark_miss
#print axioms base_not_missed
#print axioms hit_payment
#print axioms cm_overlap

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith.Ternary
