import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianJacobiPotential
import IPRADerivations.Foundations.BoundedPairSearch

/-! # Finding a large off-diagonal entry of the Gram matrix -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.Analysis.GaussianJacobi

open_ipra
open LeanProofs.IPRA.Foundations.BoundedPairSearch
open LeanProofs.IPRA.Foundations.BoundedReflection (one_ne_zero)
open GaussianRationalMetric (qnormSq squaredTolerance subst_qnormSq subst_squaredTolerance)
open RationalArgmin (left rationalLE)
open RationalJacobi (choose subst_choose choose_first choose_second twice subst_twice)
open RationalMatrixAlgebra (isEq isEq_of_eq isEq_of_ne condVal condVal_one condVal_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)} {T m k Q i j : PTm n}

def threshold (Q : PTm n) := twice (squaredTolerance one Q)
def weight (T m i j : PTm n) := qnormSq (pairing T m i j)

def pivotBit (T m Q i j : PTm n) :=
  condVal (isEq i j) zero (choose (weight T m i j) (threshold Q) zero one)

ipra_subst threshold [subst_twice,subst_squaredTolerance]
ipra_subst weight [subst_qnormSq,subst_pairing]
ipra_subst pivotBit [subst_choose,subst_weight,subst_threshold]

def pivotTest : PTm 3 :=
  pivotBit (fstT (var 2)) (fstT (sndT (var 2))) (sndT (sndT (var 2))) (var 0) (var 1)

def pick (T m k Q : PTm n) := search pivotTest k k (pairT T (pairT m Q))

def finished (T m k Q : PTm n) := le (limit k k) (pick T m k Q)

ipra_subst pick [subst_search]
ipra_subst finished [subst_pick,subst_limit]

theorem pivotTest_at (T m Q i j : PTm n) :
    Γ ⊢[PRAAx] inst3 pivotTest i j (pairT T (pairT m Q)) ≐ pivotBit T m Q i j := by
  simp only [pivotTest,inst3,subst_pivotBit,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]
  ipra_pair_simp using [subst_pivotBit]

theorem pivotBit_sound (h : Γ ⊢[PRAAx] pivotBit T m Q i j ≐ one) :
    Γ ⊢[PRAAx] neg (i ≐ j) ⋏ neg (rationalLE (weight T m i j) (threshold Q)) := by
  ipra_cases (eq_or_ne i j) as [hit,miss] with [h]
  · exact one_ne_zero _ (h.eqSymm.eqTrans (condVal_one (isEq_of_eq hit)))
  · have e := h.eqSymm.eqTrans (condVal_zero (isEq_of_ne miss))
    exact .andI miss (.impI (one_ne_zero _ (e.wk.eqTrans (choose_first _ _ Prf.hyp0))))

theorem pick_sound (h : Γ ⊢[PRAAx] lt (pick T m k Q) (limit k k)) :
    let i := fstT (pick T m k Q)
    let j := sndT (pick T m k Q)
    Γ ⊢[PRAAx] lt i k ⋏ lt j k ⋏ neg (i ≐ j) ⋏
      neg (rationalLE (weight T m i j) (threshold Q)) := by
  have p := search_accepted pivotTest k k (pairT T (pairT m Q)) h
  exact .andI p.andE₁ (.andI p.andE₂.andE₁
    (pivotBit_sound ((pivotTest_at _ _ _ _ _).eqSymm.eqTrans p.andE₂.andE₂)))

theorem finished_at (hf : Γ ⊢[PRAAx] finished T m k Q)
    (hi : Γ ⊢[PRAAx] lt i k) (hj : Γ ⊢[PRAAx] lt j k)
    (hne : Γ ⊢[PRAAx] neg (i ≐ j)) :
    Γ ⊢[PRAAx] rationalLE (weight T m i j) (threshold Q) := by
  let a := weight T m i j
  let b := threshold Q
  ipra_cases (lt_or_le (left b a) (left a b)) as [big,small] with [hf,hi,hj,hne]
  · have ht := (pivotTest_at T m Q i j).eqTrans
      ((condVal_zero (isEq_of_ne hne)).eqTrans (choose_second zero one big))
    have lt' := search_of_witness pivotTest k k (pairT T (pairT m Q)) i j hi hj ht
    exact lt_irrefl _ _ (lt_of_lt_of_le lt' hf)
  · exact small

#print axioms subst_threshold
#print axioms subst_weight
#print axioms subst_pivotBit
#print axioms subst_pick
#print axioms subst_finished
#print axioms pivotTest_at
#print axioms pivotBit_sound
#print axioms pick_sound
#print axioms finished_at

end LeanProofs.IPRA.Analysis.GaussianJacobi
