import IPRADerivations.Algebra.FiniteSeries.Coefficients

/-! # Reindexing, addition and scalar action for finite coefficient sums -/

set_option autoImplicit false
set_option maxHeartbeats 1850000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem coeff_add_interchange (q F A B C D : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] coeffAdd q F (coeffAdd q F A B) (coeffAdd q F C D) ≐
      coeffAdd q F (coeffAdd q F A C) (coeffAdd q F B D) := by
  refine (add_assoc_vec _ _ _ _ _ hq).eqTrans (Prf.eqTrans ?_ (add_assoc_vec _ _ _ _ _ hq).eqSymm)
  refine sum_congr _ _ (.eqRefl _) ?_
  exact (add_assoc_vec q F B C D hq).eqSymm.eqTrans
    ((sum_congr _ _ (add_comm_vec _ _ _ _) (.eqRefl _)).eqTrans (add_assoc_vec _ _ _ _ _ hq))

theorem fold_add (f g u : PTm 2) (q F N x y z : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ inst2 u (var 0) (Syn.shift z) ≐
      coeffAdd (Syn.shift q) (Syn.shift F) (inst2 f (var 0) (Syn.shift x))
        (inst2 g (var 0) (Syn.shift y)))) :
    Γ ⊢[PRAAx] coeffSum u q F N z ≐
      coeffAdd q F (coeffSum f q F N x) (coeffSum g q F N y) := by
  ipra_induct_upto N using [subst_coeffAdd,subst_coeffSum]
  · ipra_rw [coeff_sum_zero u,coeff_sum_zero f,
      coeff_sum_zero g] using [subst_coeffAdd]
    exact (empty_add_empty _ _).eqSymm
  · ipra_step [ih,hi] with [hq] using [subst_coeffAdd,subst_coeffSum]
    ipra_rw [coeff_sum_succ u,coeff_sum_succ f,
      coeff_sum_succ g] using [subst_coeffAdd]
    exact (sum_congr _ _ ih (h.allOpen.wk2.impE hi)).eqTrans (coeff_add_interchange _ _ _ _ _ _ hq)

theorem fold_product (f g : PTm 2) (q F R S A N x y : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      coeffMul (Syn.shift q) (Syn.shift F) (Syn.shift R) (Syn.shift S) (Syn.shift A)
        (inst2 f (var 0) (Syn.shift x)) ≐ inst2 g (var 0) (Syn.shift y))) :
    Γ ⊢[PRAAx] coeffMul q F R S A (coeffSum f q F N x) ≐
      coeffSum g q F N y := by
  ipra_induct_upto N using [subst_coeffMul,subst_coeffSum]
  · ipra_rw [coeff_sum_zero f,coeff_sum_zero g] using [subst_coeffMul]
    exact empty_product _ _ _ _ _
  · ipra_step [ih,hi] with [hq] using [subst_coeffMul,subst_coeffSum]
    ipra_scope i sh Δ shifting [q,F,R,S,A]
    ipra_rw [coeff_sum_succ f,coeff_sum_succ g] using [subst_coeffMul]
    exact (mul_add_vec q' F' R' S' A' _ _ hq).eqTrans
      (sum_congr _ _ ih (h.allOpen.wk2.impE hi))

theorem fold_scale (f g : PTm 2) (q F a N x y : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      coeffScale (Syn.shift q) (Syn.shift F) (Syn.shift a) (inst2 f (var 0) (Syn.shift x)) ≐
        inst2 g (var 0) (Syn.shift y))) :
    Γ ⊢[PRAAx] coeffScale q F a (coeffSum f q F N x) ≐
      coeffSum g q F N y := by
  ipra_induct_upto N using [subst_coeffScale,subst_coeffSum]
  · ipra_rw [coeff_sum_zero f,coeff_sum_zero g] using [subst_coeffScale]
    exact scalar_zero_vec _ _ _
  · ipra_step [ih,hi] with [hq] using [subst_coeffScale,subst_coeffSum]
    ipra_rw [coeff_sum_succ f,coeff_sum_succ g,scalar_sum_vec _ _ _ _ _ hq]
      using [subst_coeffScale]
    exact sum_congr _ _ ih (h.allOpen.wk.wk.impE hi)

private def args (q F R S A x : PTm n) :=
  pairT (pairT q F) (pairT (pairT R S) (pairT A x))
omit [Coefficients] in
ipra_subst args

private def act (f : PTm 2) : PTm 2 :=
  let a := fstT (var 1)
  let b := fstT (sndT (var 1))
  let c := sndT (sndT (var 1))
  coeffMul (fstT a) (sndT a) (fstT b) (sndT b) (fstT c) (inst2 f (var 0) (sndT c))

private theorem act_at (f : PTm 2) (q F R S A x i : PTm n) :
    Γ ⊢[PRAAx] inst2 (act f) i (args q F R S A x) ≐ coeffMul q F R S A (inst2 f i x) := by
  ipra_eval [act,args,subst_coeffMul,subst_inst2]
  exact mul_pair_congr _ _ _ _ (.eqRefl _) (congrInst2 f (.eqRefl i)
    (snd_pair (pairT q F) (pairT (pairT R S) (pairT A x))).sndE.sndE)

theorem fold_action (f g : PTm 2) (q F R S a A N x y : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      coeffScale (Syn.shift q) (Syn.shift F) (Syn.shift a)
        (coeffMul (Syn.shift q) (Syn.shift F) (Syn.shift R) (Syn.shift S) (Syn.shift A)
          (inst2 f (var 0) (Syn.shift x))) ≐ inst2 g (var 0) (Syn.shift y))) :
    Γ ⊢[PRAAx] coeffScale q F a (coeffMul q F R S A (coeffSum f q F N x)) ≐
      coeffSum g q F N y := by
  have prod : Γ ⊢[PRAAx] coeffMul q F R S A (coeffSum f q F N x) ≐
      coeffSum (act f) q F N (args q F R S A x) := by
    apply fold_product _ _ _ _ _ _ _ _ _ _ hq
    ipra_enter [_hi] using [subst_args]
    exact (act_at _ _ _ _ _ _ _ _).eqSymm
  refine (scalar_right_congr _ _ _ prod).eqTrans (fold_scale _ _ _ _ _ _ _ _ hq ?_)
  ipra_enter [hi] using [subst_args]
  exact (scalar_right_congr _ _ _ (act_at _ _ _ _ _ _ _ _)).eqTrans (h.allOpen.wk.impE hi)

theorem fold_zero (f : PTm 2) (q F N x : PTm n)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      inst2 f (var 0) (Syn.shift x) ≐ coeffZero (Syn.shift q) (Syn.shift F))) :
    Γ ⊢[PRAAx] coeffSum f q F N x ≐ coeffZero q F := by
  ipra_induct_upto N using [subst_coeffSum,subst_coeffZero]
  · exact coeff_sum_zero _ _ _ _
  · ipra_step [ih,hi] using [subst_coeffSum,subst_coeffZero]
    refine (coeff_sum_succ _ _ _ _ _).eqTrans ?_
    exact (sum_congr _ _ ih (h.allOpen.wk2.impE hi)).eqTrans (empty_add_empty _ _)

def prefixData (q F x : PTm n) := pairT q (pairT F x)
omit [Coefficients] in
ipra_subst prefixData

def prefixBody (g : PTm 2) : PTm 2 :=
  let y := sndT (var 1)
  coeffSum g (fstT (var 1)) (fstT y) (succ (var 0)) (sndT y)

theorem prefix_at (g : PTm 2) (q F x i : PTm n) :
    Γ ⊢[PRAAx] inst2 (prefixBody g) i (prefixData q F x) ≐ coeffSum g q F (succ i) x := by
  ipra_eval [prefixBody,prefixData,subst_coeffSum]

theorem fold_congr (f g : PTm 2) (q F N x y : PTm n)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      inst2 f (var 0) (Syn.shift x) ≐ inst2 g (var 0) (Syn.shift y))) :
    Γ ⊢[PRAAx] coeffSum f q F N x ≐ coeffSum g q F N y := by
  ipra_induct_upto N using [subst_coeffSum]
  · exact (coeff_sum_zero _ _ _ _).eqTrans (coeff_sum_zero _ _ _ _).eqSymm
  · ipra_step [ih,hi] using [subst_coeffSum]
    ipra_rw [coeff_sum_succ f,coeff_sum_succ g]
    exact sum_congr _ _ ih (h.allOpen.wk2.impE hi)

theorem empty_add_fold (f : PTm 2) (q F N x : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] coeffAdd q F (coeffZero q F) (coeffSum f q F N x) ≐
      coeffSum f q F N x := by
  ipra_induct N using [subst_coeffAdd,subst_coeffZero,subst_coeffSum]
  · ipra_rw [coeff_sum_zero] using [subst_coeffAdd]
    exact empty_add_empty _ _
  · ipra_step [ih] with [hq] using [subst_coeffAdd,subst_coeffZero,subst_coeffSum]
    ipra_rw [coeff_sum_succ] using [subst_coeffAdd]
    exact (add_assoc_vec _ _ _ _ _ hq).eqSymm.eqTrans (sum_congr _ _ ih (.eqRefl _))

private theorem reverse_prefix (f g : PTm 2) (q F m x y t : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (succ m)) ⟶
      inst2 f (var 0) (Syn.shift x) ≐ inst2 g (monus (Syn.shift m) (var 0)) (Syn.shift y)))
    (ht : Γ ⊢[PRAAx] le t (succ m)) :
    Γ ⊢[PRAAx] coeffAdd q F (coeffSum f q F t x)
      (coeffSum g q F (monus (succ m) t) y) ≐ coeffSum g q F (succ m) y := by
  ipra_induct_upto t using [subst_coeffAdd,subst_coeffSum]
  · ipra_rw [coeff_sum_zero,monus_zero] using [subst_coeffAdd,subst_coeffSum]
    exact empty_add_fold _ _ _ _ _ hq
  · ipra_step [ih,hi] with [hq,ht] using [subst_coeffAdd,subst_coeffSum]
    ipra_scope i sh Δ shifting [q,F,m,x,y]
    have live := lt_of_lt_of_le hi ht
    have tip := h.allOpen.wk2.impE live
    have cut := (Common.monus_succ_of_lt live).eqTrans (congrSucc (succ_monus_succ m' i))
    ipra_rw [cut,coeff_sum_succ g] at ih using [subst_coeffAdd,subst_coeffSum]
    ipra_rw [coeff_sum_succ f,succ_monus_succ] using [subst_coeffAdd,subst_coeffSum]
    refine (add_assoc_vec _ _ _ _ _ hq).eqTrans (Prf.eqTrans ?_ ih)
    exact sum_congr _ _ (.eqRefl _) ((add_comm_vec _ _ _ _).eqTrans (sum_congr _ _ (.eqRefl _) tip))

theorem fold_reverse (f g : PTm 2) (q F m x y : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (succ m)) ⟶
      inst2 f (var 0) (Syn.shift x) ≐ inst2 g (monus (Syn.shift m) (var 0)) (Syn.shift y))) :
    Γ ⊢[PRAAx] coeffSum f q F (succ m) x ≐ coeffSum g q F (succ m) y := by
  have eq := reverse_prefix f g q F m x y (succ m) hq h (le_refl _)
  ipra_rw [monus_self,coeff_sum_zero] at eq using [subst_coeffAdd,subst_coeffSum]
  exact (empty_add_fold f q F (succ m) x hq).eqSymm.eqTrans ((add_comm_vec _ _ _ _).eqTrans eq)

#print axioms coeff_add_interchange
#print axioms fold_add
#print axioms fold_product
#print axioms fold_scale
#print axioms fold_action
#print axioms fold_zero
#print axioms prefix_at
#print axioms fold_congr
#print axioms empty_add_fold
#print axioms fold_reverse

end LeanProofs.IPRA.Algebra.FiniteSeries
