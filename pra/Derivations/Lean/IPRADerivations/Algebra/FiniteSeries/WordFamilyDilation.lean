import IPRADerivations.Algebra.FiniteSeries.WordPrograms
import IPRADerivations.Algebra.FiniteSeries.WordPowers
import IPRADerivations.Algebra.FiniteSeries.TupleProduct

/-! # Dilation of a product of coefficient tables

Each member of the family is given by its raw exponent-word table.
Pack the tables into degrees before multiplying. -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.FamilyComposition

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def packedFamily (g : PTm 2) (q F R S d L m x : PTm n) :=
  jetProduct (mapFamily packProgram g) q F R S (wordLength d L) m (packData d L q F x)
omit [Coefficients] in
ipra_subst packedFamily [subst_jetProduct,subst_wordLength,subst_packData]

def dilatedFamily (g : PTm 2) (q F R S d L p m x : PTm n) :=
  jetProduct (mapFamily dilateProgram g) q F R S (wordLength d L) m (dilateData d L q F p x)
omit [Coefficients] in
ipra_subst dilatedFamily [subst_jetProduct,subst_wordLength,subst_dilateData]

theorem packed_family_support (g : PTm 2) (q F R S d L m x : PTm n) :
    Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) q F (wordLength d L) (packedFamily g q F R S d L m x) := by
  unfold packedFamily
  ipra_binduct m using [subst_jetSupport,subst_jetProduct]
  · ipra_rw [jet_product_zero] using [subst_jetSupport]
    exact jet_support_const _ _ _ _ _ _ (word_mask_zero _ _)
  · ipra_step [ih] using [subst_jetSupport,subst_jetProduct,subst_wordLength,subst_packData]
    ipra_rw [jet_product_succ,pack_map_at] using [subst_jetSupport,subst_jetMul]
    exact jet_support_mul _ _ _ _ _ _ _ _ _ (word_support_closed _ _) ih (word_table_support _ _ _ _ _)

theorem word_dilation_family (g : PTm 2) (q F R S d L p m x : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    Γ ⊢[PRAAx] wordDilation q F d L p (packedFamily g q F R S d L m x) ≐
      dilatedFamily g q F R S d L p m x := by
  unfold packedFamily dilatedFamily
  ipra_induct m using [subst_wordDilation,subst_jetProduct]
  · ipra_rw [jet_product_zero,jet_product_zero] using [subst_wordDilation]
    exact word_dilation_unit _ _ _ _ _ _ _ hq hF hR
  · ipra_step [ih] with [hq,hF] using [subst_wordDilation,subst_jetProduct,subst_wordLength,
      subst_packData,subst_dilateData]
    ipra_rw [jet_product_succ,jet_product_succ,pack_map_at,dilate_map_at]
      using [subst_wordDilation,subst_jetMul]
    exact (word_dilation_mul _ _ _ _ _ _ _ _ _ (le_trans Common.one_le_two hq) hF
      (packed_family_support _ _ _ _ _ _ _ _ _) (word_table_support _ _ _ _ _)).eqTrans
      (jet_mul_congr _ _ _ _ _ ih (.eqRefl _))

#print axioms packed_family_support
#print axioms word_dilation_family

end LeanProofs.IPRA.Algebra.FiniteSeries
