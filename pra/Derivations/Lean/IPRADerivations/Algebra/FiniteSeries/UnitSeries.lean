import IPRADerivations.Algebra.FiniteSeries.ConstantCoefficient
import IPRADerivations.Algebra.FiniteSeries.JetMapSupport
import IPRADerivations.Algebra.FiniteSeries.WordPeriod

/-! # Packed series with constant coefficient one

Track support, normalization and the initial coefficient together.
All three properties pass through a coefficient homomorphism. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def wordUnitSeries (q F R S d L A : PTm n) :=
  let N := wordLength d L
  jetSupport wordMask (pairT d L) q F N A ⋏
    (jetMul q F R S N A (jetUnit q F R S N) ≐ A) ⋏
    (entry A zero ≐ coeffUnit q F R S)
omit [Coefficients] in
ipra_subst wordUnitSeries [subst_wordLength,subst_jetSupport,subst_jetMul,subst_jetUnit,
  subst_entry,subst_coeffUnit]

theorem word_unit_series_mul (q F R S d L A B : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (a : Γ ⊢[PRAAx] wordUnitSeries q F R S d L A)
    (b : Γ ⊢[PRAAx] wordUnitSeries q F R S d L B) :
    Γ ⊢[PRAAx] wordUnitSeries q F R S d L (jetMul q F R S (wordLength d L) A B) := by
  refine .andI (jet_support_mul _ _ _ _ _ _ _ _ _ (word_support_closed _ _) a.andE₁ b.andE₁) (.andI ?_ ?_)
  · exact (jet_mul_assoc _ _ _ _ _ _ _ _ hq hF hR).eqTrans (jet_mul_congr _ _ _ _ _ (.eqRefl _) b.andE₂.andE₁)
  · exact jet_mul_unit_at_zero _ _ _ _ _ _ _ hq hF hR
      (Common.one_le_mul _ _ (Common.one_le_of_pos (word_block_pos d L)) (Common.one_le_succ d))
      a.andE₂.andE₂ b.andE₂.andE₂

theorem word_unit_series_map (f : PTm 2) (Q D R S p I r s x d L A : PTm n)
    (h : Γ ⊢[PRAAx] coeffHom f Q D R S p I r s x)
    (a : Γ ⊢[PRAAx] wordUnitSeries Q D R S d L A) :
    Γ ⊢[PRAAx] wordUnitSeries p I r s d L (jetMap f (wordLength d L) x A) := by
  refine .andI (jet_map_support _ _ _ _ _ _ _ _ _ _ _ _ _ _ h a.andE₁) (.andI ?_ ?_)
  · exact jet_map_fixed _ _ _ _ _ _ _ _ _ _ _ _ h a.andE₂.andE₁
  · exact jet_map_initial _ _ _ _ _ _ _ _ _ _ _ _ h
      (Common.one_le_mul _ _ (Common.one_le_of_pos (word_block_pos d L)) (Common.one_le_succ d)) a.andE₂.andE₂

#print axioms word_unit_series_mul
#print axioms word_unit_series_map

end LeanProofs.IPRA.Algebra.FiniteSeries
