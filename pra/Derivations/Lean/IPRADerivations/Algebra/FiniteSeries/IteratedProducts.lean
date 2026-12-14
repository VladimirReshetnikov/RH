import IPRADerivations.Algebra.FiniteSeries.TableSums

/-! # Convolution in a second variable and its triangular prefix -/

set_option autoImplicit false
set_option maxHeartbeats 1850000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def jetCrossData (q F R S N x y m : PTm n) := tripleData q F R S x y N m
omit [Coefficients] in
ipra_subst jetCrossData [subst_tripleData]

def jetCrossBody (f g : PTm 2) : PTm 2 :=
  let a := fstT (fstT (var 1))
  let b := sndT (fstT (var 1))
  let c := fstT (sndT (var 1))
  let d := sndT (sndT (var 1))
  jetMul (fstT a) (sndT a) (fstT b) (sndT b) (fstT d)
    (inst2 f (var 0) (fstT c)) (inst2 g (monus (sndT d) (var 0)) (sndT c))

theorem jet_cross_at (f g : PTm 2) (q F R S N x y m i : PTm n) :
    Γ ⊢[PRAAx] inst2 (jetCrossBody f g) i (jetCrossData q F R S N x y m) ≐
      jetMul q F R S N (inst2 f i x) (inst2 g (monus m i) y) := by
  ipra_eval [jetCrossBody,jetCrossData,tripleData,subst_jetMul,subst_inst2]
  have data := snd_pair (Γ := Γ) (pairT (pairT q F) (pairT R S)) (pairT (pairT x y) (pairT N m))
  exact jet_mul_congr _ _ _ _ _ (congrInst2 f (.eqRefl i) data.fstE.fstE)
    (congrInst2 g (congrMonus data.sndE.sndE (.eqRefl i)) data.fstE.sndE)

def jetCauchy (f g : PTm 2) (q F R S N x y m : PTm n) :=
  jetSum (jetCrossBody f g) q F N (succ m) (jetCrossData q F R S N x y m)
omit [Coefficients] in
ipra_subst jetCauchy [subst_jetSum,subst_jetCrossData]

theorem jet_cauchy_at (f g : PTm 2) (q F R S N x y m l : PTm n)
    (hl : Γ ⊢[PRAAx] lt l N) :
    Γ ⊢[PRAAx] entry (jetCauchy f g q F R S N x y m) l ≐
      coeffSum (jetSlice (jetCrossBody f g)) q F (succ m)
        (pairT l (jetCrossData q F R S N x y m)) :=
  jet_sum_at _ _ _ _ _ _ _ hl

theorem jet_cross_slice_at (f g : PTm 2) (q F R S N x y m i l : PTm n)
    (hl : Γ ⊢[PRAAx] lt l N) :
    Γ ⊢[PRAAx] inst2 (jetSlice (jetCrossBody f g)) i (pairT l (jetCrossData q F R S N x y m)) ≐
      cauchy jetEntry jetEntry q F R S (inst2 f i x) (inst2 g (monus m i) y) l :=
  (jet_slice_at _ _ _ _).eqTrans
    ((entry_congr (jet_cross_at _ _ _ _ _ _ _ _ _ _ _) (.eqRefl l)).eqTrans
      (jet_mul_at _ _ _ _ _ _ _ _ hl))

def jetPrefixData (q F N y : PTm n) := jetSumData q F N y
omit [Coefficients] in
ipra_subst jetPrefixData [subst_jetSumData]

def jetPrefixBody (g : PTm 2) : PTm 2 :=
  let a := fstT (var 1)
  let b := sndT (var 1)
  jetSum g (fstT a) (sndT a) (fstT b) (succ (var 0)) (sndT b)

theorem jet_prefix_at (g : PTm 2) (q F N y m : PTm n) :
    Γ ⊢[PRAAx] inst2 (jetPrefixBody g) m (jetPrefixData q F N y) ≐ jetSum g q F N (succ m) y := by
  ipra_eval [jetPrefixBody,jetPrefixData,jetSumData,subst_jetSum]

theorem jet_prefix_inner (g : PTm 2) (q F N y m i : PTm n) (hi : Γ ⊢[PRAAx] lt i (succ m)) :
    let v := jetPrefixData q F N y
    Γ ⊢[PRAAx] inst2 (jetPrefixBody g) (monus (succ m) i) v ≐
      jetAdd q F N (inst2 (jetPrefixBody g) (monus m i) v) (inst2 g (monus (succ m) i) y) := by
  intro v
  have e := Common.monus_succ_of_le (Common.le_of_lt_succ hi)
  refine (jet_prefix_at g q F N y _).eqTrans ((jet_sum_succ _ _ _ _ _ _).eqTrans ?_)
  refine jet_add_congr _ _ _ (Prf.eqTrans ?_ (jet_prefix_at g q F N y _).eqSymm) (.eqRefl _)
  ipra_rw [e] using [subst_jetSum]

private def summandAdd (f g u : PTm 2) (q F N t x y z : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift t) ⟶ inst2 u (var 0) (Syn.shift z) ≐
    jetAdd (Syn.shift q) (Syn.shift F) (Syn.shift N) (inst2 f (var 0) (Syn.shift x))
      (inst2 g (var 0) (Syn.shift y)))
omit [Coefficients] in
ipra_subst summandAdd [subst_jetAdd,subst_inst2,Syn.subst_shift,Syn.shift_subst]

private theorem sum_add_at (f g u : PTm 2) (q F N t x y z i : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (h : Γ ⊢[PRAAx] summandAdd f g u q F N t x y z) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] coeffSum (jetSlice u) q F t (pairT i z) ≐
      coeffAdd q F (coeffSum (jetSlice f) q F t (pairT i x))
        (coeffSum (jetSlice g) q F t (pairT i y)) := by
  refine fold_add _ _ _ _ _ _ _ _ _ hq ?_
  ipra_enter [hj] with [hi] using [subst_pairT]
  have term := h.allOpen.wk.impE hj
  refine (jet_slice_at _ _ _ _).eqTrans ((entry_congr term (.eqRefl _)).eqTrans ?_)
  exact (jet_add_at _ _ _ _ _ _ hi).eqTrans
    (sum_congr _ _ (jet_slice_at _ _ _ _).eqSymm (jet_slice_at _ _ _ _).eqSymm)

theorem jet_sum_add (f g u : PTm 2) (q F N t x y z : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift t) ⟶ inst2 u (var 0) (Syn.shift z) ≐
      jetAdd (Syn.shift q) (Syn.shift F) (Syn.shift N) (inst2 f (var 0) (Syn.shift x))
        (inst2 g (var 0) (Syn.shift y)))) :
    Γ ⊢[PRAAx] jetSum u q F N t z ≐ jetAdd q F N (jetSum f q F N t x) (jetSum g q F N t y) := by
  change Γ ⊢[PRAAx] summandAdd f g u q F N t x y z at h
  refine sequence_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hi] with [hq,h] using [subst_jetSumData,subst_jetAddData,subst_jetSum,subst_summandAdd]
  refine (jet_sum_body _ _ _ _ _ _).eqTrans (Prf.eqTrans ?_ ((jet_add_body _ _ _ _ _).eqTrans
    (sum_congr _ _ (jet_sum_at _ _ _ _ _ _ _ hi) (jet_sum_at _ _ _ _ _ _ _ hi))).eqSymm)
  exact sum_add_at _ _ _ _ _ _ _ _ _ _ _ hq h hi

theorem jet_prefix_zero_product (g : PTm 2) (q F R S N A y : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] jetMul q F R S N A (inst2 (jetPrefixBody g) zero (jetPrefixData q F N y)) ≐
      jetMul q F R S N A (inst2 g zero y) := by
  have start := (jet_prefix_at (Γ := Γ) g q F N y zero).eqTrans
    ((jet_sum_succ _ _ _ _ _ _).eqTrans
      (jet_add_congr _ _ _ (jet_sum_zero _ _ _ _ _) (.eqRefl _)))
  refine (jet_mul_congr q F R S N (.eqRefl _) start).eqTrans ?_
  exact (jet_mul_add _ _ _ _ _ _ _ _ hq).eqTrans
    ((jet_add_congr _ _ _ (jet_mul_zero _ _ _ _ _ _) (.eqRefl _)).eqTrans
      (jet_zero_add_mul _ _ _ _ _ _ _ hq))

theorem jet_cross_boundary (f g : PTm 2) (q F R S N x y m : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    let v := jetPrefixData q F N y
    Γ ⊢[PRAAx] inst2 (jetCrossBody f (jetPrefixBody g)) m (jetCrossData q F R S N x v m) ≐
      inst2 (jetCrossBody f g) m (jetCrossData q F R S N x y m) := by
  intro v
  refine (jet_cross_at f (jetPrefixBody g) q F R S N x v m m).eqTrans
    (Prf.eqTrans ?_ (jet_cross_at f g q F R S N x y m m).eqSymm)
  ipra_rw [monus_self] using [subst_jetMul,subst_inst2]
  exact jet_prefix_zero_product _ _ _ _ _ _ _ _ hq

private theorem inner_product (f g : PTm 2) (q F R S N x y m i : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hi : Γ ⊢[PRAAx] lt i (succ m)) :
    let v := jetPrefixData q F N y
    let u := jetCrossBody f (jetPrefixBody g)
    Γ ⊢[PRAAx] inst2 u i (jetCrossData q F R S N x v (succ m)) ≐
      jetAdd q F N (inst2 u i (jetCrossData q F R S N x v m))
        (inst2 (jetCrossBody f g) i (jetCrossData q F R S N x y (succ m))) := by
  intro v u
  refine (jet_cross_at f (jetPrefixBody g) q F R S N x v _ i).eqTrans ?_
  refine (jet_mul_congr q F R S N (.eqRefl _) (jet_prefix_inner g q F N y _ _ hi)).eqTrans ?_
  exact (jet_mul_add _ _ _ _ _ _ _ _ hq).eqTrans (jet_add_congr _ _ _
    (jet_cross_at f (jetPrefixBody g) q F R S N x v _ i).eqSymm
    (jet_cross_at f g q F R S N x y _ i).eqSymm)

theorem jet_tri_zero (f g : PTm 2) (q F R S N x y : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] jetCauchy f (jetPrefixBody g) q F R S N x (jetPrefixData q F N y) zero ≐
      jetCauchy f g q F R S N x y zero := by
  refine (jet_sum_succ _ _ _ _ zero _).eqTrans (Prf.eqTrans ?_ (jet_sum_succ _ _ _ _ zero _).eqSymm)
  exact jet_add_congr _ _ _ ((jet_sum_zero _ _ _ _ _).eqTrans (jet_sum_zero _ _ _ _ _).eqSymm)
    (jet_cross_boundary _ _ _ _ _ _ _ _ _ _ hq)

/-- Raising the bound on the sum of the two indices adds precisely the
Cauchy coefficient at the new bound. -/
theorem jet_tri_step (f g : PTm 2) (q F R S N x y m : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] jetCauchy f (jetPrefixBody g) q F R S N x (jetPrefixData q F N y) (succ m) ≐
      jetAdd q F N (jetCauchy f (jetPrefixBody g) q F R S N x (jetPrefixData q F N y) m)
        (jetCauchy f g q F R S N x y (succ m)) := by
  let v := jetPrefixData q F N y
  let u := jetCrossBody f (jetPrefixBody g)
  let a := jetCrossData q F R S N x v m
  let b := jetCrossData q F R S N x y (succ m)
  let c := jetCrossData q F R S N x v (succ m)
  have inside : Γ ⊢[PRAAx] jetSum u q F N (succ m) c ≐
      jetAdd q F N (jetSum u q F N (succ m) a) (jetSum (jetCrossBody f g) q F N (succ m) b) := by
    unfold a b c v u
    refine jet_sum_add _ _ _ _ _ _ _ _ _ _ hq ?_
    ipra_enter [hi] with [hq] using [subst_jetCrossData,subst_jetPrefixData]
    exact inner_product _ _ _ _ _ _ _ _ _ _ _ hq hi
  refine (jet_sum_succ u q F N (succ m) c).eqTrans ?_
  refine (jet_add_congr _ _ _ inside (jet_cross_boundary f g q F R S N x y (succ m) hq)).eqTrans ?_
  exact (jet_add_assoc _ _ _ _ _ _ hq).eqTrans
    (jet_add_congr _ _ _ (.eqRefl _) (jet_sum_succ _ _ _ _ _ _).eqSymm)

#print axioms jet_cross_at
#print axioms jet_cauchy_at
#print axioms jet_cross_slice_at
#print axioms jet_prefix_at
#print axioms jet_prefix_inner
#print axioms jet_sum_add
#print axioms jet_prefix_zero_product
#print axioms jet_cross_boundary
#print axioms jet_tri_zero
#print axioms jet_tri_step

end LeanProofs.IPRA.Algebra.FiniteSeries
