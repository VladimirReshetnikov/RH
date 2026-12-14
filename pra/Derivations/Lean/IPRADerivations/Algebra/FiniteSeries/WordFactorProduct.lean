import IPRADerivations.Algebra.FiniteSeries.WordFamilyDilation
import IPRADerivations.Algebra.FiniteSeries.ProductFactors

/-! # Compute a power from a family of factorizations

Each row expresses the same A as the product of a transformed
series and a dilated integral factor. One induction collects both
products without a division in the residue ring. -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem word_factor_product (f g : PTm 2) (q F R S d L p m A x y : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (rows : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      jetSupport wordMask (pairT (Syn.shift d) (Syn.shift L)) (Syn.shift q) (Syn.shift F)
        (wordLength (Syn.shift d) (Syn.shift L)) (inst2 g (var 0) (Syn.shift y)) ⋏
      (Syn.shift A ≐ jetMul (Syn.shift q) (Syn.shift F) (Syn.shift R) (Syn.shift S)
        (wordLength (Syn.shift d) (Syn.shift L)) (inst2 f (var 0) (Syn.shift x))
        (wordDilation (Syn.shift q) (Syn.shift F) (Syn.shift d) (Syn.shift L)
          (Syn.shift p) (inst2 g (var 0) (Syn.shift y)))))) :
    let N := wordLength d L
    let B := jetProduct g q F R S N m y
    Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) q F N B ⋏
      (jetPower q F R S N A m ≐ jetMul q F R S N (jetProduct f q F R S N m x)
        (wordDilation q F d L p B)) := by
  dsimp only
  ipra_binduct_upto m using [subst_jetPower,subst_jetSupport,subst_jetProduct,subst_wordDilation,subst_jetMul]
  · refine .andI ?_ ?_
    · ipra_rw [jet_product_zero] using [subst_jetSupport]
      exact jet_support_const _ _ _ _ _ _ (word_mask_zero _ _)
    refine (jet_power_zero _ _ _ _ _ _).eqTrans (Prf.eqSymm ?_)
    refine (jet_mul_congr _ _ _ _ _ (jet_product_zero _ _ _ _ _ _ _)
      (word_dilation_congr _ _ _ _ _ (jet_product_zero _ _ _ _ _ _ _))).eqTrans ?_
    exact (jet_mul_congr _ _ _ _ _ (.eqRefl _) (word_dilation_unit _ _ _ _ _ _ _ hq hF hR)).eqTrans
      (jet_unit_square _ _ _ _ _ hq hF hR)
  · ipra_step [ih,hi] with [hq,hF,hR] using [subst_jetSupport,subst_jetPower,subst_jetProduct,
      subst_wordDilation,subst_wordLength,subst_jetMul,pw]
    have row := rows.allOpen.wk2.impE hi
    refine .andI ?_ ?_
    · ipra_rw [jet_product_succ] using [subst_jetSupport]
      exact jet_support_mul _ _ _ _ _ _ _ _ _ (word_support_closed _ _) ih.andE₁ row.andE₁
    refine (jet_power_succ _ _ _ _ _ _ _).eqTrans ?_
    refine (jet_mul_congr _ _ _ _ _ ih.andE₂ row.andE₂).eqTrans ?_
    refine (jet_mul_interchange _ _ _ _ _ _ _ _ _ hq hF hR).eqTrans ?_
    refine jet_mul_congr _ _ _ _ _ (jet_product_succ f _ _ _ _ _ _ _).eqSymm ?_
    exact (word_dilation_mul _ _ _ _ _ _ _ _ _ (le_trans Common.one_le_two hq) hF ih.andE₁ row.andE₁).eqSymm.eqTrans
      (word_dilation_congr _ _ _ _ _ (jet_product_succ g _ _ _ _ _ _ _).eqSymm)

theorem word_factor_unit_product (f g : PTm 2) (q F R S d L p m A x y : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (rows : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      jetSupport wordMask (pairT (Syn.shift d) (Syn.shift L)) (Syn.shift q) (Syn.shift F)
        (wordLength (Syn.shift d) (Syn.shift L)) (inst2 g (var 0) (Syn.shift y)) ⋏
      (Syn.shift A ≐ jetMul (Syn.shift q) (Syn.shift F) (Syn.shift R) (Syn.shift S)
        (wordLength (Syn.shift d) (Syn.shift L)) (inst2 f (var 0) (Syn.shift x))
        (wordDilation (Syn.shift q) (Syn.shift F) (Syn.shift d) (Syn.shift L)
          (Syn.shift p) (inst2 g (var 0) (Syn.shift y))))))
    (norm : Γ ⊢[PRAAx] jetProduct f q F R S (wordLength d L) m x ≐ jetUnit q F R S (wordLength d L)) :
    let N := wordLength d L
    let B := jetMul q F R S N (jetUnit q F R S N) (jetProduct g q F R S N m y)
    Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) q F N B ⋏
      (jetPower q F R S N A m ≐ wordDilation q F d L p B) := by
  have eq := word_factor_product f g q F R S d L p m A x y hq hF hR rows
  dsimp only
  have supp := jet_support_const wordMask (pairT d L) q F (wordLength d L)
    (coeffUnit q F R S) (Γ := Γ) (word_mask_zero _ _)
  refine .andI (jet_support_mul _ _ _ _ R S _ _ _ (word_support_closed _ _) supp eq.andE₁) ?_
  refine eq.andE₂.eqTrans (Prf.eqTrans ?_ (word_dilation_mul _ _ _ _ _ _ _ _ _
    (le_trans Common.one_le_two hq) hF supp eq.andE₁).eqSymm)
  exact jet_mul_congr _ _ _ _ _ (norm.eqTrans (word_dilation_unit _ _ _ _ _ _ _ hq hF hR).eqSymm)
    (.eqRefl _)

#print axioms word_factor_product
#print axioms word_factor_unit_product

end LeanProofs.IPRA.Algebra.FiniteSeries
