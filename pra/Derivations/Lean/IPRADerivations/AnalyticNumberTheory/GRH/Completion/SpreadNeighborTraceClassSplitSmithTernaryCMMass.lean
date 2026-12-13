import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithTernaryResidue
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithTernaryZeroMass

/-! At primes different from three, count isometries using both
reduced CM blocks. In rank zero only the first block is needed. -/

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

theorem cm_count (s e : PTm n) (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le k (halfRank s e))
    (hq : Γ ⊢[PRAAx] prime q) (hl : Γ ⊢[PRAAx] le l (halfRank s e))
    (u : Γ ⊢[PRAAx] neg (p ≐ num 3)) (v : Γ ⊢[PRAAx] neg (q ≐ num 3)) :
    Γ ⊢[PRAAx] le (isoCount s e p k q l) (pairSize s e) :=
  pair_count s e hp hk hq hl (prime_pair hp hq u v)

def extra (s e p : PTm n) := pred (size (halfRank s e)) * common s e p
ipra_subst extra [subst_size,subst_halfRank,subst_common]

variable (s e : PTm n) (hp : Γ ⊢[PRAAx] prime p) (u : Γ ⊢[PRAAx] neg (p ≐ num 3))
include hp

theorem base_payment :
    Γ ⊢[PRAAx] le (common s e p + extra s e p) (rankWeight s e p zero * pairSize s e) := by
  let C := size (halfRank s e)
  have g : Γ ⊢[PRAAx] le one C := le_trans (Common.one_le_succ _)
    (word_lt (halfRank s e) zero)
  have t := mul_le_mul_right C (zero_price s e hp)
  refine le_congr ?_ (by unfold pairSize; ipra_ring) t
  unfold extra
  exact (congrMul (.eqRefl _) (Common.pos_of_one_le g)).eqTrans (by ipra_ring)

include u

theorem class_payment (hi : Γ ⊢[PRAAx] lt i (classCount s e p)) :
    Γ ⊢[PRAAx] le (common s e p + eqb (classIndex s e p zero) i * extra s e p)
      (inst2 weights i (data s e p) * pairSize s e) := by
  ipra_cases (eq_or_ne (classIndex s e p zero) i) as [d,b] with [hp,u,hi]
  · ipra_rw [eqb_of_eq d,one_mul,← d] using [subst_inst2]
    exact base_payment s e hp
  · ipra_rw [eqb_of_ne b,zero_mul,add_zero]
    have j := (class_kept s e hi).andE₁
    exact le_congr (weight_exact s e hp hi) (.eqRefl _) (mul_le_mul_left _ (cm_count s e hp j hp j u u))

theorem cm_mass :
    Γ ⊢[PRAAx] le ((classCount s e p + pred (size (halfRank s e))) * common s e p)
      (mass s e p * pairSize s e) := by
  have a := sum_delta (var 1) (x := extra s e p) (class_complete s e hp (zero_le _)).andE₁
  rw [show ∀ (u x : PTm n), inst2 (var 1 : PTm 2) u x = x by simp [inst2]] at a
  refine le_congr ((congrAdd (congrMul (sum_one_body (classCount s e p) zero) (.eqRefl (common s e p))) a).eqTrans
    (by unfold extra; ipra_ring)) (.eqRefl _) ?_
  unfold mass
  ipra_sum_lin on (classCount s e p) [hi] with [hp,u] using [subst_prime,subst_classCount,subst_extra,
    subst_common,subst_data,subst_classIndex,subst_pairSize]
  rw [inst2_dB,show ∀ (u x : PTm (n+1)), inst2 (var 1 : PTm 2) u x = x by simp [inst2]]
  ipra_rw [fst_pair,snd_pair]
  exact class_payment _ _ hp u hi

#print axioms cm_count
#print axioms base_payment
#print axioms class_payment
#print axioms cm_mass

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith.Ternary
