import IPRADerivations.Algebra.FiniteSeries.RescalePower
import IPRADerivations.Algebra.FiniteSeries.WordFamily

/-! # Rescaling a product of supported packed series

Factors need only agree with their proposed images after the common
rescaling. The length of the family and the final multiplicity are
object-language terms and may both be zero. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def rescaledFactors (f g : PTm 2) (q F R S d L z m x y : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift m) ⟶
    jetSupport wordMask (pairT (Syn.shift d) (Syn.shift L)) (Syn.shift q) (Syn.shift F)
      (wordLength (Syn.shift d) (Syn.shift L)) (inst2 f (var 0) (Syn.shift x)) ⋏
    (wordRescale (Syn.shift q) (Syn.shift F) (Syn.shift R) (Syn.shift S)
      (Syn.shift d) (Syn.shift L) (Syn.shift z) (inst2 f (var 0) (Syn.shift x)) ≐
      inst2 g (var 0) (Syn.shift y)))
omit [Coefficients] in
ipra_subst rescaledFactors [subst_jetSupport,subst_wordLength,subst_wordRescale,subst_inst2,
  Syn.subst_shift,Syn.shift_subst]

theorem word_rescale_product (f g : PTm 2) (q F R S d L z m x y : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (rows : Γ ⊢[PRAAx] rescaledFactors f g q F R S d L z m x y) :
    let N := wordLength d L
    let P := jetProduct f q F R S N m x
    Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) q F N P ⋏
      (wordRescale q F R S d L z P ≐ jetProduct g q F R S N m y) := by
  dsimp only
  unfold rescaledFactors at rows
  ipra_binduct_upto m using [subst_jetSupport,subst_jetProduct,subst_wordRescale,subst_wordLength]
  · refine .andI ?_ ?_
    · ipra_rw [jet_product_zero] using [subst_jetSupport]
      exact jet_support_const _ _ _ _ _ _ (word_mask_zero _ _)
    ipra_rw [jet_product_zero,jet_product_zero] using [subst_wordRescale]
    exact word_rescale_unit _ _ _ _ _ _ _ hq hF hR
  · ipra_step [ih,hi] with [hq,hF,hR] using [subst_jetSupport,subst_jetProduct,subst_wordRescale,
      subst_wordLength,pw]
    have row := rows.allOpen.wk2.impE hi
    refine .andI ?_ ?_
    · ipra_rw [jet_product_succ] using [subst_jetSupport]
      exact jet_support_mul _ _ _ _ _ _ _ _ _ (word_support_closed _ _) ih.andE₁ row.andE₁
    ipra_rw [jet_product_succ,jet_product_succ] using [subst_wordRescale]
    exact (word_rescale_mul _ _ _ _ _ _ _ _ _ hq hF hR ih.andE₁ row.andE₁).eqTrans
      (jet_mul_congr _ _ _ _ _ ih.andE₂ row.andE₂)

theorem word_rescale_product_power (f g : PTm 2) (q F R S d L z m x y r : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (rows : Γ ⊢[PRAAx] rescaledFactors f g q F R S d L z m x y) :
    let N := wordLength d L
    let P := jetProduct f q F R S N m x
    let Q := jetProduct g q F R S N m y
    Γ ⊢[PRAAx] wordRescale q F R S d L z (jetPower q F R S N P r) ≐ jetPower q F R S N Q r := by
  have h := word_rescale_product _ _ _ _ _ _ _ _ _ _ _ _ hq hF hR rows
  refine (word_rescale_power _ _ _ _ _ _ _ _ _ hq hF hR h.andE₁).eqTrans ?_
  ipra_rw [h.andE₂] using [subst_jetPower]

#print axioms word_rescale_product
#print axioms word_rescale_product_power

end LeanProofs.IPRA.Algebra.FiniteSeries
