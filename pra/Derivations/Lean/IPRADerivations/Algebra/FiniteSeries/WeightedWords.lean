import IPRADerivations.Algebra.FiniteSeries.WordPrograms

/-! # Multiply a family of word tables and return to exponent indices

Packing the result reproduces the full product. Scaling the packed
result by degree agrees with scaling each factor before multiplication. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.FamilyComposition

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def weightedWords (f : PTm 2) (d U q F R S m W x : PTm n) :=
  wordProjection d U (weightedProduct (mapFamily packProgram f) q F R S (wordLength d U)
    m W (packData d U q F x))
omit [Coefficients] in
ipra_subst weightedWords [subst_wordProjection,subst_weightedProduct,subst_wordLength,subst_packData]

theorem pack_map_support (f : PTm 2) (d U q F x i : PTm n) :
    Γ ⊢[PRAAx] jetSupport wordMask (pairT d U) q F (wordLength d U)
      (inst2 (mapFamily packProgram f) i (packData d U q F x)) := by
  ipra_rw [pack_map_at] using [subst_jetSupport]
  exact word_table_support _ _ _ _ _

theorem word_table_weighted (f : PTm 2) (d U q F R S m W x : PTm n) :
    Γ ⊢[PRAAx] wordTable d U q F (weightedWords f d U q F R S m W x) ≐
      weightedProduct (mapFamily packProgram f) q F R S (wordLength d U) m W (packData d U q F x) := by
  refine word_table_weighted_product _ _ _ _ _ _ _ _ _ _ ?_
  refine jet_support_weighted_product _ _ _ _ _ _ _ _ _ _ _ (word_mask_zero _ _)
    (word_support_closed _ _) ?_
  ipra_enter [_hi] using [subst_wordLength,subst_packData]
  exact pack_map_support _ _ _ _ _ _ _

theorem word_dilation_weighted_words (f : PTm 2) (d U q F R S p m W x : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    Γ ⊢[PRAAx] wordDilation q F d U p (wordTable d U q F (weightedWords f d U q F R S m W x)) ≐
      weightedProduct (mapFamily dilateProgram f) q F R S (wordLength d U) m W (dilateData d U q F p x) := by
  refine (word_dilation_congr _ _ _ _ _ (word_table_weighted _ _ _ _ _ _ _ _ _ _)).eqTrans ?_
  refine word_dilation_weighted _ _ _ _ _ _ _ _ _ _ _ _ _ hq hF hR ?_
  ipra_enter [_hi] using [subst_packData,subst_dilateData]
  exact .andI (pack_map_support _ _ _ _ _ _ _)
    ((word_dilation_congr _ _ _ _ _ (pack_map_at _ _ _ _ _ _ _)).eqTrans
      (dilate_map_at _ _ _ _ _ _ _ _).eqSymm)

#print axioms pack_map_support
#print axioms word_table_weighted
#print axioms word_dilation_weighted_words

end LeanProofs.IPRA.Algebra.FiniteSeries
