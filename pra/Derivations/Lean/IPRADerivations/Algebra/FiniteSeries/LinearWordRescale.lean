import IPRADerivations.Algebra.FiniteSeries.LinearConvolution
import IPRADerivations.Algebra.FiniteSeries.RescalePower
import IPRADerivations.Algebra.FiniteSeries.WordTable

/-! # Returning a prefactor computed in an extension

A zero-preserving map commutes with packing raw word coefficients.
A linear map also commutes with rescaling by a parameter from the
base. Together these allow a prefactor to be projected only once. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.SequenceComposition (sequence_eq_of_entries)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem jet_map_word_table (j : PTm 2) (Q J q F y d L W : PTm n)
    (nil : Γ ⊢[PRAAx] inst2 j (coeffZero Q J) y ≐ coeffZero q F) :
    Γ ⊢[PRAAx] jetMap j (wordLength d L) y (wordTable d L Q J W) ≐
      wordTable d L q F (jetMap j (wordBlock d L) y W) := by
  refine sequence_eq_of_entries _ _ _ _ _ ?_
  ipra_enter [hi] with [nil] using [subst_jetMap,subst_wordTable,subst_wordTableData,
    subst_wordBlock,subst_wordLength,subst_inst2,subst_coeffZero]
  ipra_scope i sh Δ shifting [d,L]
  refine (jet_map_at j _ _ _ _ hi).eqTrans ?_
  ipra_cases (eq_or_ne (inst2 wordMask i (pairT d' L')) zero) as [ok,miss] with [hi,nil]
  · refine (congrInst2 j (word_table_hit _ _ _ _ _ _ hi ok) (.eqRefl _)).eqTrans ?_
    exact ((jet_map_at j _ _ _ _ (div_mod_at (x := i) (word_block_pos d' L')).andE₂).eqSymm).eqTrans
      (word_table_hit _ _ _ _ _ _ hi ok).eqSymm
  · refine (congrInst2 j (jet_support_at _ _ _ _ _ _ _ (word_table_support _ _ _ _ _) hi miss)
      (.eqRefl _)).eqTrans ?_
    exact nil.eqTrans (jet_support_at _ _ _ _ _ _ _ (word_table_support _ _ _ _ _) hi miss).eqSymm

theorem jet_linear_word_rescale (f j : PTm 2) (q F R S J r s x y d L Z B : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hF : Γ ⊢[PRAAx] le one F) (hJ : Γ ⊢[PRAAx] le one J)
    (hom : Γ ⊢[PRAAx] coeffHom f q F R S q J r s x)
    (lin : Γ ⊢[PRAAx] coeffLinear f j q F R S J r s x y) :
    let N := wordLength d L
    Γ ⊢[PRAAx] jetMap j N y (wordRescale q J r s d L (inst2 f Z x) B) ≐
      wordRescale q F R S d L Z (jetMap j N y B) := by
  dsimp only
  refine sequence_eq_of_entries _ _ _ _ _ ?_
  ipra_enter [hi] with [hq,hF,hJ,hom,lin] using [subst_coeffHom,subst_coeffLinear,subst_jetMap,
    subst_wordLength,subst_wordRescale,subst_inst2,subst_tripleData]
  refine (jet_map_at j _ _ _ _ hi).eqTrans (Prf.eqTrans ?_ (word_rescale_at _ _ _ _ _ _ _ _ _ hi).eqSymm)
  refine (congrInst2 j ((word_rescale_at _ _ _ _ _ _ _ _ _ hi).eqTrans
    (coeff_mul_comm _ _ _ _ _ _ hq hJ)) (.eqRefl _)).eqTrans ?_
  refine (congrInst2 j (mul_pair_congr _ _ _ _ (.eqRefl _)
    (coeff_map_power _ _ _ _ _ _ _ _ _ _ _ _ hom).eqSymm) (.eqRefl _)).eqTrans ?_
  refine (coeff_linear_mul _ _ _ _ _ _ _ _ _ _ _ _ _ lin).eqTrans ?_
  exact (coeff_mul_comm _ _ _ _ _ _ hq hF).eqTrans
    (mul_pair_congr _ _ _ _ (.eqRefl _) (jet_map_at j _ _ _ _ hi).eqSymm)

theorem jet_linear_rescaled_product (f j : PTm 2) (q F R S J r s x y d L Z W A C : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hF : Γ ⊢[PRAAx] le one F) (hJ : Γ ⊢[PRAAx] le one J)
    (hom : Γ ⊢[PRAAx] coeffHom f q F R S q J r s x)
    (lin : Γ ⊢[PRAAx] coeffLinear f j q F R S J r s x y)
    (image : Γ ⊢[PRAAx] jetMap f (wordLength d L) x A ≐ C) :
    let N := wordLength d L
    let U := jetMap j (wordBlock d L) y W
    Γ ⊢[PRAAx] jetMap j N y (wordRescale q J r s d L (inst2 f Z x)
      (jetMul q J r s N (wordTable d L q J W) C)) ≐
      wordRescale q F R S d L Z (jetMul q F R S N (wordTable d L q F U) A) := by
  intro N U
  refine (jet_linear_word_rescale f j _ _ _ _ _ _ _ _ _ _ _ _ _ hq hF hJ hom lin).eqTrans ?_
  refine word_rescale_congr _ _ _ _ _ _ (.eqRefl _) ?_
  refine (jet_map_congr j N y (jet_mul_congr _ _ _ _ _ (.eqRefl _) image.eqSymm)).eqTrans ?_
  refine (jet_linear_mul f j _ _ _ _ _ _ _ _ _ _ _ _ lin).eqTrans ?_
  exact jet_mul_congr _ _ _ _ _ (jet_map_word_table j _ _ _ _ _ _ _ _ lin.andE₁) (.eqRefl _)

#print axioms jet_linear_rescaled_product
#print axioms jet_map_word_table
#print axioms jet_linear_word_rescale

end LeanProofs.IPRA.Algebra.FiniteSeries
