import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalWeightTransfer

/-! # The weight at a representative only depends on its class

At the two samples compare the original rational weights on the
discarded part of the class. The sums agree as codes even when the
input weights only agree as rational numbers. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 27000

namespace LeanProofs.IPRA.Analysis.RationalMatrixFamilies.WeightRepresentatives

open_ipra
open LeanProofs.IPRA.Foundations.FiniteKeyLookup (sameFiber subst_sameFiber)
open GaussianRationalFubini (row_entry)
open RationalArgmin (rationalEq subst_rationalEq)
open RationalArithmetic (select_one)
open RationalDivision (rationalEq_of_eq rationalEq_trans)
open RationalFiberSum (sendTo send_at send_miss)
open RationalFiniteSum (sum_ext termwiseEq subst_term)
open RationalMatrixAlgebra (condVal_one condVal_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {key count A B W : PTm 2} {N z i j k l : PTm n}

def preserves (A B key W : PTm 2) (N k i j z : PTm n) :=
  sameFiber key key N k (pairT i z) (pairT j z) ⋏
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    inst2 key (var 0) (pairT (Syn.shift i) (Syn.shift z)) ≐
      inst2 key (Syn.shift k) (pairT (Syn.shift i) (Syn.shift z)) ⟶
    neg (inst2 A (var 0) (Syn.shift z) ≐ inst2 B (var 0) (Syn.shift z)) ⟶
    rationalEq (weightAt W (var 0) (Syn.shift j) (Syn.shift z))
      (weightAt W (var 0) (Syn.shift i) (Syn.shift z)))

ipra_subst preserves [Syn.shift_subst,Syn.subst_shift,subst_sameFiber,neg,subst_rationalEq,
  subst_weightAt,subst_inst2]

theorem in_class (si : Γ ⊢[PRAAx] inst2 count i z ≐ N) (hl : Γ ⊢[PRAAx] lt l N)
    (dest : Γ ⊢[PRAAx] inst2 (representative A B key count) l (pairT i z) ≐ k) :
    Γ ⊢[PRAAx] inst2 key l (pairT i z) ≐ inst2 key k (pairT i z) := by
  have h := (found A B key si hl).andE₂.eqSymm.eqTrans
    (congrInst2 (augmented A B key) dest (.eqRefl _))
  have e := (augmented_at A B key l i z).eqSymm.eqTrans (h.eqTrans (augmented_at _ _ _ _ _ _))
  exact (snd_pair _ _).eqSymm.eqTrans ((congrSnd e).eqTrans (snd_pair _ _))

theorem omitted_same (h : Γ ⊢[PRAAx] preserves A B key W N k i j z)
    (hl : Γ ⊢[PRAAx] lt l N)
    (e : Γ ⊢[PRAAx] inst2 key l (pairT i z) ≐ inst2 key k (pairT i z)) :
    Γ ⊢[PRAAx] rationalEq (weightAt (omitWeights A B W) l j z) (weightAt (omitWeights A B W) l i z) := by
  ipra_rw [omitted_weight A B W l j z,omitted_weight A B W l i z] using [subst_rationalEq]
  ipra_rcases eq_or_ne (inst2 A l z) (inst2 B l z) as hit | miss with [h,hl,e]
  · exact rationalEq_of_eq ((condVal_one (eqb_of_eq hit)).eqTrans (condVal_one (eqb_of_eq hit)).eqSymm)
  refine rationalEq_trans (rationalEq_of_eq (condVal_zero (eqb_of_ne miss))) ?_
  refine rationalEq_trans ?_ (rationalEq_of_eq (condVal_zero (eqb_of_ne miss)).eqSymm)
  ipra_elim h.andE₂ at l with [hl,e,miss] using [neg,subst_inst2,subst_pairT,subst_rationalEq,subst_weightAt]

def entry (A B key count W : PTm 2) (k l i z : PTm n) :=
  inst2 (GaussianRationalFubini.rowBody (sendTo (representative A B key count) (omitWeights A B W))) l (pairT k (pairT i z))

theorem entry_same (h : Γ ⊢[PRAAx] preserves A B key W N k i j z)
    (si : Γ ⊢[PRAAx] inst2 count i z ≐ N) (sj : Γ ⊢[PRAAx] inst2 count j z ≐ N)
    (hl : Γ ⊢[PRAAx] lt l N) :
    Γ ⊢[PRAAx] rationalEq (entry A B key count W k l j z) (entry A B key count W k l i z) := by
  let tag := representative A B key count
  let V := omitWeights A B W
  refine rationalEq_trans (rationalEq_of_eq (row_entry _ _ _ _)) ?_
  refine rationalEq_trans ?_ (rationalEq_of_eq (row_entry _ _ _ _).eqSymm)
  ipra_rcases eq_or_ne (inst2 tag l (pairT i z)) k as yes | no with [h,si,sj,hl]
  · have dest := same_destination A B h.andE₁ si sj hl yes
    rw [send_at,send_at]
    exact rationalEq_trans (rationalEq_of_eq (select_one _ _ _ (eqb_of_eq dest)))
      (rationalEq_trans (omitted_same h hl (in_class si hl yes))
        (rationalEq_of_eq (select_one _ _ _ (eqb_of_eq yes)).eqSymm))
  have back : neg (inst2 tag l (pairT i z) ≐ k) :: Γ ⊢[PRAAx] sameFiber key key N k (pairT j z) (pairT i z) :=
    .andI h.andE₁.andE₂ h.andE₁.andE₁
  have miss : neg (inst2 tag l (pairT i z) ≐ k) :: Γ ⊢[PRAAx]
      neg (k ≐ inst2 tag l (pairT j z)) :=
    .impI (no.wk.impE (same_destination A B back.wk sj.wk si.wk hl.wk Prf.hyp0.eqSymm))
  exact rationalEq_of_eq ((send_miss V miss).eqTrans (send_miss V (Order.ne_symm no)).eqSymm)

theorem collected_same (h : Γ ⊢[PRAAx] preserves A B key W N k i j z)
    (si : Γ ⊢[PRAAx] inst2 count i z ≐ N) (sj : Γ ⊢[PRAAx] inst2 count j z ≐ N) :
    Γ ⊢[PRAAx] weightAt (collected A B key count W) k j z ≐ weightAt (collected A B key count W) k i z := by
  have readRow {r : PTm n} (size : Γ ⊢[PRAAx] inst2 count r z ≐ N) :=
    (route_at (representative A B key count) (omitWeights A B W) k size).eqTrans
      (RationalFiberSum.grouped_at _ _ _ _ _)
  refine (readRow sj).eqTrans (Prf.eqTrans ?_ (readRow si).eqSymm)
  apply sum_ext
  unfold termwiseEq
  ipra_enter [hl] with [h,si,sj] using [subst_preserves,subst_rationalEq,subst_term,subst_inst2]
  simpa only [entry,GaussianRationalFubini.row_body_at,RationalFiniteSum.term] using
    entry_same h si sj hl

#print axioms entry_same
#print axioms collected_same

end LeanProofs.IPRA.Analysis.RationalMatrixFamilies.WeightRepresentatives
