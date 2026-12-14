import IPRADerivations.Algebra.FiniteSeries.DilationConstants
import IPRADerivations.Algebra.FiniteSeries.WordDilation
import IPRADerivations.Algebra.FiniteSeries.WeightedProduct

/-! Scaling by homogeneous degree commutes with powers and weighted products.
The factors need only be supported at valid word addresses. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem word_dilation_congr (q F d U p : PTm n) {A B : PTm n} (e : Γ ⊢[PRAAx] A ≐ B) :
    Γ ⊢[PRAAx] wordDilation q F d U p A ≐ wordDilation q F d U p B := by
  ipra_rw [e] using [subst_wordDilation]

theorem word_dilation_power (q F R S d U p A m : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hA : Γ ⊢[PRAAx] jetSupport wordMask (pairT d U) q F (wordLength d U) A) :
    let N := wordLength d U
    Γ ⊢[PRAAx] wordDilation q F d U p (jetPower q F R S N A m) ≐
      jetPower q F R S N (wordDilation q F d U p A) m := by
  dsimp only
  ipra_induct m using [subst_wordDilation,subst_wordLength,subst_jetPower]
  · ipra_rw [jet_power_zero,jet_power_zero] using [subst_wordDilation]
    exact word_dilation_unit _ _ _ _ _ _ _ hq hF hR
  · ipra_step [ih] with [hq,hF,hA] using [subst_wordDilation,subst_wordLength,
      subst_jetSupport,subst_jetPower]
    ipra_rw [jet_power_succ,jet_power_succ] using [subst_wordDilation]
    refine (word_dilation_mul _ _ _ _ _ _ _ _ _ (le_trans Common.one_le_two hq) hF
      ?_ hA).eqTrans (jet_mul_congr _ _ _ _ _ ih (.eqRefl _))
    exact jet_support_power _ _ _ _ _ _ _ _ _ (word_mask_zero _ _) (word_support_closed _ _) hA

theorem word_dilation_weighted (f g : PTm 2) (q F R S d U p m W x y : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (rows : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      jetSupport wordMask (pairT (Syn.shift d) (Syn.shift U)) (Syn.shift q) (Syn.shift F)
        (wordLength (Syn.shift d) (Syn.shift U)) (inst2 f (var 0) (Syn.shift x)) ⋏
      (wordDilation (Syn.shift q) (Syn.shift F) (Syn.shift d) (Syn.shift U) (Syn.shift p)
        (inst2 f (var 0) (Syn.shift x)) ≐ inst2 g (var 0) (Syn.shift y)))) :
    let N := wordLength d U
    Γ ⊢[PRAAx] wordDilation q F d U p (weightedProduct f q F R S N m W x) ≐
      weightedProduct g q F R S N m W y := by
  intro N
  suffices h : Γ ⊢[PRAAx] jetSupport wordMask (pairT d U) q F N (weightedProduct f q F R S N m W x) ⋏
      (wordDilation q F d U p (weightedProduct f q F R S N m W x) ≐
        weightedProduct g q F R S N m W y) from h.andE₂
  unfold N
  ipra_binduct_upto m using [subst_wordDilation,subst_wordLength,subst_jetSupport,subst_weightedProduct]
  · refine .andI ?_ ?_
    · ipra_rw [weighted_product_zero] using [subst_jetSupport]
      exact jet_support_const _ _ _ _ _ _ (word_mask_zero _ _)
    · refine (word_dilation_congr _ _ _ _ _ (weighted_product_zero _ _ _ _ _ _ _ _)).eqTrans
        (Prf.eqTrans ?_ (weighted_product_zero _ _ _ _ _ _ _ _).eqSymm)
      exact word_dilation_unit _ _ _ _ _ _ _ hq hF hR
  · ipra_step [ih,hi] with [hq,hF,hR] using [subst_wordDilation,subst_wordLength,
      subst_jetSupport,subst_weightedProduct,pw]
    ipra_scope i sh Δ shifting [R,S,W]
    have row := rows.allOpen.wk2.impE hi
    have supp := jet_support_power _ _ _ _ R' S' _ _ (entry W' i)
      (word_mask_zero _ _) (word_support_closed _ _) row.andE₁
    refine .andI ?_ ?_
    · ipra_rw [weighted_product_succ] using [subst_jetSupport]
      exact jet_support_mul _ _ _ _ _ _ _ _ _ (word_support_closed _ _) ih.andE₁ supp
    · refine (word_dilation_congr _ _ _ _ _ (weighted_product_succ _ _ _ _ _ _ _ _ _)).eqTrans
        (Prf.eqTrans ?_ (weighted_product_succ _ _ _ _ _ _ _ _ _).eqSymm)
      refine (word_dilation_mul _ _ _ _ _ _ _ _ _ (le_trans Common.one_le_two hq) hF
        ih.andE₁ supp).eqTrans (jet_mul_congr _ _ _ _ _ ih.andE₂ ?_)
      exact (word_dilation_power _ _ _ _ _ _ _ _ _ hq hF hR row.andE₁).eqTrans
        (jet_power_congr _ _ _ _ _ row.andE₂ (.eqRefl _))

#print axioms word_dilation_congr
#print axioms word_dilation_power
#print axioms word_dilation_weighted

end LeanProofs.IPRA.Algebra.FiniteSeries
