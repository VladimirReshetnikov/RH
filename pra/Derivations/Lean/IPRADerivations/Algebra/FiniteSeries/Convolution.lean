import IPRADerivations.Algebra.FiniteSeries.Folds
import IPRADerivations.Analysis.RationalArithmetic.RationalArithmetic
import IPRADerivations.Core.Signum

/-! # Cauchy products of coefficient programs -/

set_option autoImplicit false
set_option maxHeartbeats 1850000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Signum (sg sg_zero sg_succ)
open LeanProofs.IPRA.Analysis.RationalArithmetic (select subst_select select_zero select_one)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def crossData (q F R S x y m : PTm n) :=
  pairT (pairT (pairT q F) (pairT R S)) (pairT (pairT x y) m)
omit [Coefficients] in
ipra_subst crossData

def crossBody (f g : PTm 2) : PTm 2 :=
  let a := fstT (fstT (var 1))
  let b := sndT (fstT (var 1))
  let c := fstT (sndT (var 1))
  let m := sndT (sndT (var 1))
  coeffMul (fstT a) (sndT a) (fstT b) (sndT b)
    (inst2 f (var 0) (fstT c)) (inst2 g (monus m (var 0)) (sndT c))

theorem cross_at (f g : PTm 2) (q F R S x y m i : PTm n) :
    Γ ⊢[PRAAx] inst2 (crossBody f g) i (crossData q F R S x y m) ≐
      coeffMul q F R S (inst2 f i x) (inst2 g (monus m i) y) := by
  ipra_eval [crossBody,crossData,subst_coeffMul,subst_inst2]
  have data := snd_pair (Γ := Γ) (pairT (pairT q F) (pairT R S)) (pairT (pairT x y) m)
  exact mul_pair_congr _ _ _ _ (congrInst2 f (.eqRefl i) data.fstE.fstE)
    (congrInst2 g (congrMonus data.sndE (.eqRefl i)) data.fstE.sndE)

def cauchy (f g : PTm 2) (q F R S x y m : PTm n) :=
  coeffSum (crossBody f g) q F (succ m) (crossData q F R S x y m)
omit [Coefficients] in
ipra_subst cauchy [subst_coeffSum,subst_crossData]

theorem cauchy_comm (f g : PTm 2) (q F R S x y m : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hF : Γ ⊢[PRAAx] le one F) :
    Γ ⊢[PRAAx] cauchy f g q F R S x y m ≐ cauchy g f q F R S y x m := by
  unfold cauchy
  refine fold_reverse _ _ _ _ _ _ _ hq ?_
  ipra_enter [hi] with [hq,hF] using [subst_crossData]
  ipra_scope i sh Δ shifting [q,F,R,S]
  refine (cross_at f g _ _ _ _ _ _ _ _).eqTrans (Prf.eqTrans ?_ (cross_at g f _ _ _ _ _ _ _ _).eqSymm)
  ipra_rw [Common.monus_monus_of_le (Common.le_of_lt_succ hi)] using [subst_coeffMul,subst_inst2]
  exact coeff_mul_comm q' F' R' S' _ _ hq hF

def productData (q F R S x y : PTm n) :=
  pairT (pairT (pairT q F) (pairT R S)) (pairT x y)
omit [Coefficients] in
ipra_subst productData

def productBody (f g : PTm 2) : PTm 2 :=
  let a := fstT (fstT (var 1))
  let b := sndT (fstT (var 1))
  let c := sndT (var 1)
  cauchy f g (fstT a) (sndT a) (fstT b) (sndT b) (fstT c) (sndT c) (var 0)

theorem product_at (f g : PTm 2) (q F R S x y m : PTm n) :
    Γ ⊢[PRAAx] inst2 (productBody f g) m (productData q F R S x y) ≐ cauchy f g q F R S x y m := by
  ipra_eval [productBody,productData,subst_cauchy]

private def sameThrough (f g : PTm 2) (x y m : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift (succ m)) ⟶
    inst2 f (var 0) (Syn.shift x) ≐ inst2 g (var 0) (Syn.shift y))
omit [Coefficients] in
ipra_subst sameThrough [subst_inst2,Syn.subst_shift,Syn.shift_subst]

omit [Coefficients] in
private theorem same_through_at {f g : PTm 2} {x y m : PTm n} (i : PTm n)
    (h : Γ ⊢[PRAAx] sameThrough f g x y m) (hi : Γ ⊢[PRAAx] lt i (succ m)) :
    Γ ⊢[PRAAx] inst2 f i x ≐ inst2 g i y := by
  ipra_elim h at i with [hi] using [sameThrough,subst_inst2]

theorem cauchy_congr (f g f' g' : PTm 2) (q F R S x y x' y' m : PTm n)
    (hf : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (succ m)) ⟶
      inst2 f (var 0) (Syn.shift x) ≐ inst2 f' (var 0) (Syn.shift x')))
    (hg : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (succ m)) ⟶
      inst2 g (var 0) (Syn.shift y) ≐ inst2 g' (var 0) (Syn.shift y'))) :
    Γ ⊢[PRAAx] cauchy f g q F R S x y m ≐ cauchy f' g' q F R S x' y' m := by
  apply fold_congr (crossBody f g) (crossBody f' g')
  change Γ ⊢[PRAAx] sameThrough g g' y y' m at hg
  ipra_enter [hi] with [hg] using [subst_crossData,subst_sameThrough]
  ipra_scope i sh Δ shifting [m]
  refine (cross_at f g _ _ _ _ _ _ _ _).eqTrans (Prf.eqTrans ?_ (cross_at f' g' _ _ _ _ _ _ _ _).eqSymm)
  refine mul_pair_congr _ _ _ _ (hf.allOpen.wk.impE hi) ?_
  have hj : Δ ⊢[PRAAx] lt (monus m' i) (succ m') :=
    (succ_monus_succ _ _).eqTrans (Common.monus_le_self _ _)
  exact same_through_at _ hg hj

theorem cauchy_add (f g u h : PTm 2) (q F R S x y z w m : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hs : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (succ m)) ⟶
      inst2 u (var 0) (Syn.shift z) ≐ coeffAdd (Syn.shift q) (Syn.shift F)
        (inst2 f (var 0) (Syn.shift x)) (inst2 g (var 0) (Syn.shift y)))) :
    Γ ⊢[PRAAx] cauchy u h q F R S z w m ≐
      coeffAdd q F (cauchy f h q F R S x w m) (cauchy g h q F R S y w m) := by
  unfold cauchy
  refine fold_add _ _ _ _ _ _ _ _ _ hq ?_
  ipra_enter [hi] with [hq] using [subst_crossData]
  ipra_rw [cross_at u h,cross_at f h,cross_at g h,hs.allOpen.wk.impE hi]
    using [subst_coeffMul,subst_coeffAdd]
  exact add_mul_vec _ _ _ _ _ _ _ hq

theorem cauchy_scale (f u h : PTm 2) (q F R S a x z w m : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hs : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (succ m)) ⟶
      inst2 u (var 0) (Syn.shift z) ≐ coeffScale (Syn.shift q) (Syn.shift F) (Syn.shift a)
        (inst2 f (var 0) (Syn.shift x)))) :
    Γ ⊢[PRAAx] cauchy u h q F R S z w m ≐ coeffScale q F a (cauchy f h q F R S x w m) := by
  unfold cauchy
  refine .eqSymm (fold_scale _ _ _ _ _ _ _ _ hq ?_)
  ipra_enter [hi] with [hq] using [subst_crossData]
  ipra_rw [cross_at u h,cross_at f h,hs.allOpen.wk.impE hi] using [subst_coeffMul,subst_coeffScale]
  exact (coeff_scalar_left _ _ _ _ _ _ _ hq).eqSymm

def constantData (q F X : PTm n) := pairT q (pairT F X)
omit [Coefficients] in
ipra_subst constantData

def constantBody : PTm 2 :=
  let y := sndT (var 1)
  select (sg (var 0)) (sndT y) (coeffZero (fstT (var 1)) (fstT y))

private theorem constant_at (q F X i : PTm n) :
    Γ ⊢[PRAAx] inst2 constantBody i (constantData q F X) ≐ select (sg i) X (coeffZero q F) := by
  ipra_eval [constantBody,constantData,subst_coeffZero,subst_select,sg]

theorem constant_zero (q F X : PTm n) :
    Γ ⊢[PRAAx] inst2 constantBody zero (constantData q F X) ≐ X :=
  (constant_at _ _ _ _).eqTrans (select_zero _ _ _ sg_zero)

theorem constant_succ (q F X i : PTm n) :
    Γ ⊢[PRAAx] inst2 constantBody (succ i) (constantData q F X) ≐ coeffZero q F :=
  (constant_at _ _ _ _).eqTrans (select_one _ _ _ (sg_succ i))

private theorem constant_prefix (g : PTm 2) (q F R S X y m N : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] coeffSum (crossBody constantBody g) q F (succ N)
      (crossData q F R S (constantData q F X) y m) ≐ coeffMul q F R S X (inst2 g m y) := by
  ipra_induct N using [subst_coeffSum,subst_crossData,subst_constantData,
    subst_coeffMul,subst_inst2]
  · refine (coeff_sum_succ _ _ _ _ _).eqTrans ?_
    refine (sum_congr _ _ (coeff_sum_zero _ _ _ _) (cross_at _ _ _ _ _ _ _ _ _ _)).eqTrans ?_
    refine (zero_add_product _ _ _ _ _ _ hq).eqTrans ?_
    exact mul_pair_congr _ _ _ _ (constant_zero _ _ _) (congrInst2 _ (monus_zero _) (.eqRefl _))
  · ipra_step [ih] with [hq] using [subst_coeffSum,subst_crossData,subst_constantData,
      subst_coeffMul,subst_inst2]
    ipra_scope i sh Δ shifting [q,F,R,S,X,y,m]
    have tail := (cross_at (Γ := Δ) constantBody g q' F' R' S' (constantData q' F' X') y' m' (succ i)).eqTrans
      ((mul_pair_congr _ _ _ _ (constant_succ _ _ _ _) (.eqRefl _)).eqTrans (empty_left_product _ _ _ _ _))
    refine (coeff_sum_succ _ _ _ _ _).eqTrans ((sum_congr _ _ ih tail).eqTrans ?_)
    exact (add_comm_vec _ _ _ _).eqTrans (zero_add_product _ _ _ _ _ _ hq)

theorem cauchy_constant (g : PTm 2) (q F R S X y m : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] cauchy constantBody g q F R S (constantData q F X) y m ≐
      coeffMul q F R S X (inst2 g m y) :=
  constant_prefix g q F R S X y m m hq

#print axioms cross_at
#print axioms cauchy_comm
#print axioms product_at
#print axioms cauchy_congr
#print axioms cauchy_add
#print axioms cauchy_scale
#print axioms constant_zero
#print axioms constant_succ
#print axioms cauchy_constant

end LeanProofs.IPRA.Algebra.FiniteSeries
