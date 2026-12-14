import IPRADerivations.Algebra.DividedPowers.TableSumProducts
import IPRADerivations.Algebra.FiniteSeries.IteratedProducts

/-! # Total-degree truncation of a product of divided-power sums

The outer sum tracks polynomial degree. Each product within a
diagonal uses binomial convolution in the derivative index. -/

set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def tableCrossBody (f g : PTm 2) : PTm 2 :=
  let a := fstT (fstT (var 1))
  let b := sndT (fstT (var 1))
  let c := fstT (sndT (var 1))
  let d := sndT (sndT (var 1))
  tableMul (fstT a) (sndT a) (fstT b) (sndT b) (fstT d)
    (inst2 f (var 0) (fstT c)) (inst2 g (monus (sndT d) (var 0)) (sndT c))

theorem table_cross_at (f g : PTm 2) (q F R S N x y m i : PTm n) :
    Γ ⊢[PRAAx] inst2 (tableCrossBody f g) i (jetCrossData q F R S N x y m) ≐
      tableMul q F R S N (inst2 f i x) (inst2 g (monus m i) y) := by
  ipra_eval [tableCrossBody,jetCrossData,tripleData,subst_tableMul,subst_inst2]
  have data := snd_pair (Γ := Γ) (pairT (pairT q F) (pairT R S)) (pairT (pairT x y) (pairT N m))
  exact table_mul_congr _ _ _ _ _ (congrInst2 f (.eqRefl i) data.fstE.fstE)
    (congrInst2 g (congrMonus data.sndE.sndE (.eqRefl i)) data.fstE.sndE)

def tableCauchy (f g : PTm 2) (q F R S N x y m : PTm n) :=
  jetSum (tableCrossBody f g) q F N (succ m) (jetCrossData q F R S N x y m)
omit [Coefficients] in
ipra_subst tableCauchy [subst_jetSum,subst_jetCrossData]

theorem table_prefix_zero_product (g : PTm 2) (q F R S N A y : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hF : Γ ⊢[PRAAx] le one F) :
    Γ ⊢[PRAAx] tableMul q F R S N A (inst2 (jetPrefixBody g) zero (jetPrefixData q F N y)) ≐
      tableMul q F R S N A (inst2 g zero y) := by
  have start := (jet_prefix_at (Γ := Γ) g q F N y zero).eqTrans
    ((jet_sum_succ _ _ _ _ _ _).eqTrans
      (jet_add_congr _ _ _ (jet_sum_zero _ _ _ _ _) (.eqRefl _)))
  refine (table_mul_congr q F R S N (.eqRefl _) start).eqTrans ?_
  exact (table_mul_add _ _ _ _ _ _ _ _ hq hF).eqTrans
    ((jet_add_congr _ _ _ (table_mul_zero _ _ _ _ _ _ hq hF) (.eqRefl _)).eqTrans
      (table_zero_add_mul _ _ _ _ _ _ _ hq))

theorem table_cross_boundary (f g : PTm 2) (q F R S N x y m : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hF : Γ ⊢[PRAAx] le one F) :
    let v := jetPrefixData q F N y
    Γ ⊢[PRAAx] inst2 (tableCrossBody f (jetPrefixBody g)) m (jetCrossData q F R S N x v m) ≐
      inst2 (tableCrossBody f g) m (jetCrossData q F R S N x y m) := by
  intro v
  refine (table_cross_at f (jetPrefixBody g) q F R S N x v m m).eqTrans
    (Prf.eqTrans ?_ (table_cross_at f g q F R S N x y m m).eqSymm)
  ipra_rw [monus_self] using [subst_tableMul,subst_inst2]
  exact table_prefix_zero_product _ _ _ _ _ _ _ _ hq hF

private theorem inner_product (f g : PTm 2) (q F R S N x y m i : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hF : Γ ⊢[PRAAx] le one F) (hi : Γ ⊢[PRAAx] lt i (succ m)) :
    let v := jetPrefixData q F N y
    let u := tableCrossBody f (jetPrefixBody g)
    Γ ⊢[PRAAx] inst2 u i (jetCrossData q F R S N x v (succ m)) ≐
      jetAdd q F N (inst2 u i (jetCrossData q F R S N x v m))
        (inst2 (tableCrossBody f g) i (jetCrossData q F R S N x y (succ m))) := by
  intro v u
  refine (table_cross_at f (jetPrefixBody g) q F R S N x v _ i).eqTrans ?_
  refine (table_mul_congr q F R S N (.eqRefl _) (jet_prefix_inner g q F N y _ _ hi)).eqTrans ?_
  exact (table_mul_add _ _ _ _ _ _ _ _ hq hF).eqTrans (jet_add_congr _ _ _
    (table_cross_at f (jetPrefixBody g) q F R S N x v _ i).eqSymm
    (table_cross_at f g q F R S N x y _ i).eqSymm)

theorem table_tri_zero (f g : PTm 2) (q F R S N x y : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hF : Γ ⊢[PRAAx] le one F) :
    Γ ⊢[PRAAx] tableCauchy f (jetPrefixBody g) q F R S N x (jetPrefixData q F N y) zero ≐
      tableCauchy f g q F R S N x y zero := by
  refine (jet_sum_succ _ _ _ _ zero _).eqTrans (Prf.eqTrans ?_ (jet_sum_succ _ _ _ _ zero _).eqSymm)
  exact jet_add_congr _ _ _ ((jet_sum_zero _ _ _ _ _).eqTrans (jet_sum_zero _ _ _ _ _).eqSymm)
    (table_cross_boundary _ _ _ _ _ _ _ _ _ _ hq hF)

/-- Raising the bound on the sum of the two indices adds precisely the
Cauchy coefficient at the new bound. -/
theorem table_tri_step (f g : PTm 2) (q F R S N x y m : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hF : Γ ⊢[PRAAx] le one F) :
    Γ ⊢[PRAAx] tableCauchy f (jetPrefixBody g) q F R S N x (jetPrefixData q F N y) (succ m) ≐
      jetAdd q F N (tableCauchy f (jetPrefixBody g) q F R S N x (jetPrefixData q F N y) m)
        (tableCauchy f g q F R S N x y (succ m)) := by
  let v := jetPrefixData q F N y
  let u := tableCrossBody f (jetPrefixBody g)
  let a := jetCrossData q F R S N x v m
  let b := jetCrossData q F R S N x y (succ m)
  let c := jetCrossData q F R S N x v (succ m)
  have inside : Γ ⊢[PRAAx] jetSum u q F N (succ m) c ≐
      jetAdd q F N (jetSum u q F N (succ m) a) (jetSum (tableCrossBody f g) q F N (succ m) b) := by
    unfold a b c v u
    refine jet_sum_add _ _ _ _ _ _ _ _ _ _ hq ?_
    ipra_enter [hi] with [hq,hF] using [subst_jetCrossData,subst_jetPrefixData]
    exact inner_product _ _ _ _ _ _ _ _ _ _ _ hq hF hi
  refine (jet_sum_succ u q F N (succ m) c).eqTrans ?_
  refine (jet_add_congr _ _ _ inside (table_cross_boundary f g q F R S N x y (succ m) hq hF)).eqTrans ?_
  exact (jet_add_assoc _ _ _ _ _ _ hq).eqTrans
    (jet_add_congr _ _ _ (.eqRefl _) (jet_sum_succ _ _ _ _ _ _).eqSymm)

#print axioms table_cross_at
#print axioms table_prefix_zero_product
#print axioms table_cross_boundary
#print axioms table_tri_zero
#print axioms table_tri_step

end LeanProofs.IPRA.Algebra.DividedPowers
