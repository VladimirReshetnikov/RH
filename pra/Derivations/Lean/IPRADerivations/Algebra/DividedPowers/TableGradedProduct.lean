import IPRADerivations.Algebra.DividedPowers.TableTriangle
import IPRADerivations.Algebra.DividedPowers.TableOrder
import IPRADerivations.Algebra.FiniteSeries.GradedProduct

/-! # Products whose outer summands have increasing vanishing order

Sum diagonals through degree m. All entries of the remaining
terms vanish once the order reaches the table length. -/

set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (sequence_congr_bounded)
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def tableRowsThrough (f g u : PTm 2) (q F R S N x y z m : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift (succ m)) ⟶
    inst2 u (var 0) (Syn.shift z) ≐ tableCauchy f g (Syn.shift q) (Syn.shift F)
      (Syn.shift R) (Syn.shift S) (Syn.shift N) (Syn.shift x) (Syn.shift y) (var 0))
omit [Coefficients] in
ipra_subst tableRowsThrough [Syn.subst_shift,Syn.shift_subst,subst_inst2,subst_tableCauchy]

theorem table_triangle_sum (f g u : PTm 2) (q F R S N x y z m : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hF : Γ ⊢[PRAAx] le one F)
    (h : Γ ⊢[PRAAx] tableRowsThrough f g u q F R S N x y z m) :
    Γ ⊢[PRAAx] jetSum u q F N (succ m) z ≐
      tableCauchy f (jetPrefixBody g) q F R S N x (jetPrefixData q F N y) m := by
  ipra_induct_upto m using [subst_jetSum,subst_tableCauchy,subst_jetPrefixData]
  · ipra_specialize h at zero as e using [tableRowsThrough,subst_inst2,subst_tableCauchy]
    refine (jet_sum_succ _ _ _ _ zero _).eqTrans ?_
    refine (jet_add_congr _ _ _ (jet_sum_zero _ _ _ _ _) (e.impE (Common.one_le_succ _))).eqTrans ?_
    exact (jet_add_comm _ _ _ _ _).eqTrans ((jet_add_zero_sum _ _ _ _ _ _ hq).eqTrans
      (table_tri_zero _ _ _ _ _ _ _ _ _ hq hF).eqSymm)
  · ipra_step [ih,hi] with [hq,hF,h] using
      [subst_jetSum,subst_tableCauchy,subst_jetPrefixData,subst_tableRowsThrough]
    ipra_scope i sh Δ
    have next : Δ ⊢[PRAAx] lt (succ i) (succ (sh m)) := (succ_monus_succ _ _).eqTrans hi
    ipra_specialize h at (succ i) as hv using [tableRowsThrough,subst_inst2,subst_tableCauchy]
    exact (jet_sum_succ _ _ _ _ _ _).eqTrans ((jet_add_congr _ _ _ ih (hv.impE next)).eqTrans
      (table_tri_step _ _ _ _ _ _ _ _ _ _ hq hF).eqSymm)

theorem table_vanish_zero_mul (q F R S N A B a b : PTm n)
    (hA : Γ ⊢[PRAAx] jetVanish q F N A a) (hB : Γ ⊢[PRAAx] jetVanish q F N B b)
    (h : Γ ⊢[PRAAx] le N (a+b)) :
    Γ ⊢[PRAAx] tableMul q F R S N A B ≐ jetZero q F N := by
  have vanish := table_vanish_mul q F R S N A B a b hA hB
  apply sequence_congr_bounded (binomialProductBody jetEntry jetEntry) (var 1)
  ipra_enter [hi] with [h,vanish] using [subst_productData,subst_coeffZero,subst_jetVanish,subst_tableMul]
  have e := jet_vanish_at _ _ _ _ _ _ vanish hi (lt_of_lt_of_le hi h)
  exact (sequence_decode _ hi).eqSymm.eqTrans e

private theorem product_row (g : PTm 2) (q F R S N A y a m i : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hF : Γ ⊢[PRAAx] le one F)
    (hN : Γ ⊢[PRAAx] le N (a * succ m))
    (hi : Γ ⊢[PRAAx] lt i (succ m)) (hA : Γ ⊢[PRAAx] jetVanish q F N A (a*i))
    (hg : Γ ⊢[PRAAx] gradedThrough g q F N y a m) :
    Γ ⊢[PRAAx] tableMul q F R S N A (jetSum g q F N (succ m) y) ≐
      tableMul q F R S N A (inst2 (jetPrefixBody g) (monus m i) (jetPrefixData q F N y)) := by
  refine .eqTrans (table_mul_sum_cut g q F R S N A y (monus (succ m) i) (succ m)
    hq hF (Common.monus_le_self _ _) ?_) ?_
  · unfold gradedThrough at hg
    ipra_enter [hj,cut] with [hA,hN] using [subst_jetVanish,subst_tableMul,subst_jetZero]
    ipra_scope j sh Δ shifting [a,i,m]
    have ht := le_trans (Common.le_add_monus (Γ := Δ) (succ m') i')
      (add_le_add₂ (le_refl _) cut)
    have hb := le_congr (.eqRefl _) (mul_add a' i' j) (le_trans hN (mul_le_mul_left a' ht))
    exact table_vanish_zero_mul _ _ _ _ _ _ _ _ _ hA (hg.allOpen.wk2.impE hj) hb

  · refine table_mul_congr _ _ _ _ _ (.eqRefl _) (Prf.eqTrans ?_ (jet_prefix_at _ _ _ _ _ _).eqSymm)
    ipra_rw [Common.monus_succ_of_le (Common.le_of_lt_succ hi)] using [subst_jetSum]

/-- At a sufficient outer cutoff all products above its last diagonal
vanish at every retained degree, so the sum is a full product. -/
theorem table_triangle_product (f g : PTm 2) (q F R S N x y a m : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hF : Γ ⊢[PRAAx] le one F)
    (hN : Γ ⊢[PRAAx] le N (a * succ m))
    (hf : Γ ⊢[PRAAx] gradedThrough f q F N x a m) (hg : Γ ⊢[PRAAx] gradedThrough g q F N y a m) :
    Γ ⊢[PRAAx] tableCauchy f (jetPrefixBody g) q F R S N x (jetPrefixData q F N y) m ≐
      tableMul q F R S N (jetSum f q F N (succ m) x) (jetSum g q F N (succ m) y) := by
  refine .eqSymm ((table_mul_comm _ _ _ _ _ _ _ hq hF).eqTrans
    (table_sum_product _ _ _ _ _ _ _ _ _ _ _ hq hF ?_))
  unfold gradedThrough at hf
  ipra_enter [hi] with [hq,hF,hN,hg] using
    [subst_jetSum,subst_jetCrossData,subst_jetPrefixData,subst_gradedThrough]
  exact (table_mul_comm _ _ _ _ _ _ _ hq hF).eqTrans
    ((product_row _ _ _ _ _ _ _ _ _ _ _ hq hF hN hi (hf.allOpen.wk.impE hi) hg).eqTrans
      (table_cross_at _ _ _ _ _ _ _ _ _ _ _).eqSymm)

#print axioms table_triangle_sum
#print axioms table_vanish_zero_mul
#print axioms table_triangle_product

end LeanProofs.IPRA.Algebra.DividedPowers
