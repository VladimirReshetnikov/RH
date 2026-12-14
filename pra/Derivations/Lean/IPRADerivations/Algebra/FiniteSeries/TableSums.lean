import IPRADerivations.Algebra.FiniteSeries.Tables
import IPRADerivations.Algebra.FiniteSeries.Distributivity

/-! # Sums of finite tables, their entries and products -/

set_option autoImplicit false
set_option maxHeartbeats 1850000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def jetSlice (f : PTm 2) : PTm 2 :=
  entry (inst2 f (var 0) (sndT (var 1))) (fstT (var 1))

omit [Coefficients] in
theorem jet_slice_at (f : PTm 2) (i x j : PTm n) :
    Γ ⊢[PRAAx] inst2 (jetSlice f) j (pairT i x) ≐ entry (inst2 f j x) i := by
  ipra_eval [jetSlice,subst_entry,subst_inst2]
  exact entry_congr (congrInst2 f (.eqRefl j) (snd_pair i x)) (.eqRefl i)

def jetSumData (q F m x : PTm n) := pairT (pairT q F) (pairT m x)
omit [Coefficients] in
ipra_subst jetSumData

def jetSumBody (f : PTm 2) : PTm 2 :=
  let a := fstT (var 1)
  let b := sndT (var 1)
  coeffSum (jetSlice f) (fstT a) (sndT a) (fstT b) (pairT (var 0) (sndT b))

theorem jet_sum_body (f : PTm 2) (q F m x i : PTm n) :
    Γ ⊢[PRAAx] inst2 (jetSumBody f) i (jetSumData q F m x) ≐
      coeffSum (jetSlice f) q F m (pairT i x) := by
  ipra_eval [jetSumBody,jetSumData,subst_coeffSum]

/-- Retain N degrees of the sum of m series. -/
def jetSum (f : PTm 2) (q F N m x : PTm n) :=
  sequence (jetSumBody f) N (jetSumData q F m x)
omit [Coefficients] in
ipra_subst jetSum [subst_sequence,subst_jetSumData]

theorem jet_sum_at (f : PTm 2) (q F N m x i : PTm n) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] entry (jetSum f q F N m x) i ≐ coeffSum (jetSlice f) q F m (pairT i x) :=
  (sequence_decode _ hi).eqTrans (jet_sum_body f q F m x i)

theorem jet_sum_succ (f : PTm 2) (q F N m x : PTm n) :
    Γ ⊢[PRAAx] jetSum f q F N (succ m) x ≐
      jetAdd q F N (jetSum f q F N m x) (inst2 f m x) := by
  refine sequence_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hi] using [subst_jetSumData,subst_jetAddData,subst_jetSum,subst_inst2]
  refine (jet_sum_body _ _ _ _ _ _).eqTrans (Prf.eqTrans ?_ (jet_add_body _ _ _ _ _).eqSymm)
  exact (coeff_sum_succ _ _ _ _ _).eqTrans
    (sum_congr _ _ (jet_sum_at _ _ _ _ _ _ _ hi).eqSymm (jet_slice_at _ _ _ _))

/-- A single summand is unchanged when its entries are already
reduced by scalar multiplication. -/
theorem jet_sum_one (f : PTm 2) (q F N x a A : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (h : Γ ⊢[PRAAx] inst2 f zero x ≐ jetScale q F N a A) :
    Γ ⊢[PRAAx] jetSum f q F N one x ≐ jetScale q F N a A := by
  refine sequence_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hi] with [hq,h] using
    [subst_jetSumData,subst_jetScaleData,subst_jetScale,subst_inst2]
  refine (jet_sum_body _ _ _ _ _ _).eqTrans (Prf.eqTrans ?_ (jet_scale_body _ _ _ _ _).eqSymm)
  refine (coeff_sum_succ _ _ _ zero _).eqTrans ?_
  refine (sum_congr _ _ (coeff_sum_zero _ _ _ _) ?_).eqTrans (zero_scalar _ _ _ _ hq)
  exact (jet_slice_at _ _ _ _).eqTrans
    ((entry_congr h (.eqRefl _)).eqTrans (jet_scale_at _ _ _ _ _ _ hi))

def jetZero (q F N : PTm n) := sequence (var 1) N (coeffZero q F)
omit [Coefficients] in
ipra_subst jetZero [subst_sequence,subst_coeffZero]

theorem jet_zero_at (q F N i : PTm n) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] entry (jetZero q F N) i ≐ coeffZero q F :=
  sequence_decode (var 1) hi

theorem jet_sum_zero (f : PTm 2) (q F N x : PTm n) :
    Γ ⊢[PRAAx] jetSum f q F N zero x ≐ jetZero q F N := by
  apply sequence_congr_bounded (jetSumBody f) (var 1)
  ipra_enter [_hi] using [subst_jetSumData,subst_coeffZero]
  exact (jet_sum_body f _ _ _ _ _).eqTrans (coeff_sum_zero _ _ _ _)

theorem jet_mul_zero (q F R S N A : PTm n) :
    Γ ⊢[PRAAx] jetMul q F R S N A (jetZero q F N) ≐ jetZero q F N := by
  apply sequence_congr_bounded (productBody jetEntry jetEntry) (var 1)
  ipra_enter [hm] using [subst_productData,subst_jetZero,subst_coeffZero]
  refine (product_at _ _ _ _ _ _ _ _ _).eqTrans ?_
  unfold cauchy
  refine fold_zero _ _ _ _ _ ?_
  ipra_enter [_hi] with [hm] using [subst_crossData,subst_jetZero]
  refine (cross_at _ _ _ _ _ _ _ _ _ _).eqTrans ?_
  refine (mul_pair_congr _ _ _ _ (.eqRefl _) ((jet_entry _ _).eqTrans
    (jet_zero_at _ _ _ _ ?_))).eqTrans (empty_product _ _ _ _ _)
  exact lt_of_le_of_lt (Common.monus_le_self _ _) hm

theorem jet_zero_add_mul (q F R S N A B : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] jetAdd q F N (jetZero q F N) (jetMul q F R S N A B) ≐ jetMul q F R S N A B := by
  apply sequence_congr_bounded jetAddBody (productBody jetEntry jetEntry)
  ipra_enter [hm] with [hq] using [subst_jetAddData,subst_jetZero,subst_jetMul,subst_productData]
  refine (jet_add_body _ _ _ _ _).eqTrans (Prf.eqTrans ?_ (product_at _ _ _ _ _ _ _ _ _).eqSymm)
  refine (sum_congr _ _ (jet_zero_at _ _ _ _ hm) (jet_mul_at _ _ _ _ _ _ _ _ hm)).eqTrans ?_
  exact empty_add_fold _ _ _ _ _ hq

theorem jet_sum_product (f g : PTm 2) (q F R S N A t x y : PTm n)
    (hq : Γ ⊢[PRAAx] le one q)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift t) ⟶
      jetMul (Syn.shift q) (Syn.shift F) (Syn.shift R) (Syn.shift S) (Syn.shift N) (Syn.shift A)
        (inst2 f (var 0) (Syn.shift x)) ≐ inst2 g (var 0) (Syn.shift y))) :
    Γ ⊢[PRAAx] jetMul q F R S N A (jetSum f q F N t x) ≐ jetSum g q F N t y := by
  ipra_induct_upto t using [subst_jetMul,subst_jetSum]
  · refine (jet_mul_congr _ _ _ _ _ (.eqRefl A) (jet_sum_zero f q F N x)).eqTrans ?_
    exact (jet_mul_zero q F R S N A).eqTrans (jet_sum_zero g q F N y).eqSymm
  · ipra_step [ih,hi] with [hq] using [subst_jetMul,subst_jetSum]
    refine (jet_mul_congr _ _ _ _ _ (.eqRefl _) (jet_sum_succ f _ _ _ _ _)).eqTrans
      (Prf.eqTrans ?_ (jet_sum_succ g _ _ _ _ _).eqSymm)
    exact (jet_mul_add _ _ _ _ _ _ _ _ hq).eqTrans
      (jet_add_congr _ _ _ ih (h.allOpen.wk2.impE hi))

private def summandAction (f g : PTm 2) (q F R S N a A t x y : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift t) ⟶
    jetScale (Syn.shift q) (Syn.shift F) (Syn.shift N) (Syn.shift a)
      (jetAct (Syn.shift q) (Syn.shift F) (Syn.shift R) (Syn.shift S) (Syn.shift N) (Syn.shift A)
        (inst2 f (var 0) (Syn.shift x))) ≐ inst2 g (var 0) (Syn.shift y))
omit [Coefficients] in
ipra_subst summandAction [subst_jetScale,subst_jetAct,subst_inst2,Syn.subst_shift,Syn.shift_subst]

private theorem action_at (f g : PTm 2) (q F R S N a A t x y i : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (h : Γ ⊢[PRAAx] summandAction f g q F R S N a A t x y)
    (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] coeffScale q F a (coeffMul q F R S A
      (coeffSum (jetSlice f) q F t (pairT i x))) ≐
        coeffSum (jetSlice g) q F t (pairT i y) := by
  refine fold_action (jetSlice f) (jetSlice g) q F R S a A t (pairT i x) (pairT i y) hq ?_
  ipra_enter [hj] with [hi] using [subst_pairT]
  have image := h.allOpen.wk.impE hj
  refine (scalar_right_congr _ _ _ (mul_pair_congr _ _ _ _ (.eqRefl _) (jet_slice_at f _ _ _))).eqTrans ?_
  refine .eqTrans ?_ (jet_slice_at g _ _ _).eqSymm
  refine .eqTrans ?_ (entry_congr image (.eqRefl _))
  exact ((jet_scale_at _ _ _ _ _ _ hi).eqTrans
    (scalar_right_congr _ _ _ (jet_act_at _ _ _ _ _ _ _ _ hi))).eqSymm

theorem jet_sum_action (f g : PTm 2) (q F R S N a A t x y : PTm n)
    (hq : Γ ⊢[PRAAx] le one q)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift t) ⟶
      jetScale (Syn.shift q) (Syn.shift F) (Syn.shift N) (Syn.shift a)
        (jetAct (Syn.shift q) (Syn.shift F) (Syn.shift R) (Syn.shift S) (Syn.shift N) (Syn.shift A)
          (inst2 f (var 0) (Syn.shift x))) ≐ inst2 g (var 0) (Syn.shift y))) :
    Γ ⊢[PRAAx] jetScale q F N a (jetAct q F R S N A (jetSum f q F N t x)) ≐ jetSum g q F N t y := by
  change Γ ⊢[PRAAx] summandAction f g q F R S N a A t x y at h
  apply sequence_congr_bounded jetScaleBody (jetSumBody g)
  ipra_enter [hi] with [hq,h] using
    [subst_summandAction,subst_jetScaleData,subst_jetSumData,subst_jetAct,subst_jetSum]
  refine (jet_scale_body _ _ _ _ _).eqTrans (Prf.eqTrans ?_ (jet_sum_body g _ _ _ _ _).eqSymm)
  refine (scalar_right_congr _ _ _ ((jet_act_at _ _ _ _ _ _ _ _ hi).eqTrans
    (mul_pair_congr _ _ _ _ (.eqRefl _) (jet_sum_at f _ _ _ _ _ _ hi)))).eqTrans ?_
  exact action_at f g _ _ _ _ _ _ _ _ _ _ _ hq h hi

#print axioms jet_slice_at
#print axioms jet_sum_body
#print axioms jet_sum_at
#print axioms jet_sum_succ
#print axioms jet_sum_one
#print axioms jet_zero_at
#print axioms jet_sum_zero
#print axioms jet_mul_zero
#print axioms jet_zero_add_mul
#print axioms jet_sum_product
#print axioms jet_sum_action

end LeanProofs.IPRA.Algebra.FiniteSeries
