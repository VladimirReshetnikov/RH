import IPRADerivations.Algebra.FiniteSeries.MonicTranslation
import IPRADerivations.Algebra.FiniteSeries.TranslatedImage
import IPRADerivations.Algebra.FiniteSeries.EvaluationHom

/-! # A split linear extension of each weighted packet

Evaluate at Y² + δ and recover coefficients by keeping
the even powers and evaluating them at X − δ. The projection respects
multiplication by every original coefficient. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries.MonicCoefficients

open_ipra
open Coefficients
open LeanProofs.IPRA.Algebra.FiniteAlgebra.MonicBasis (basis subst_basis)
open LeanProofs.IPRA.Algebra.FiniteAlgebra (doubled_degree)
open LeanProofs.IPRA.Algebra.PolynomialWords (weightedRoot weighted_root_lt)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}


def translationEmbeddingData (q p D s u δ : PTm n) :=
  packedEvalData q (two*D) (translatedRelation q p D u δ) s (translatedParameter q p D s u δ) D
omit [Coefficients] in
ipra_subst translationEmbeddingData [subst_packedEvalData,subst_translatedRelation,subst_translatedParameter]

variable [ModularCoefficients] [CoordinateCoefficients] [MonicCoefficients]

theorem translated_hom (q p D S u δ s : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le two D) :
    let R := weightedRoot q p u
    let r := translatedRelation q p D u δ
    Γ ⊢[PRAAx] coeffHom packedEvalBody q D R S q (two*D) r s (translationEmbeddingData q p D s u δ) := by
  have dim := le_trans Common.one_le_two hD
  have hr := translated_relation_lt q p D u δ (le_trans Common.one_le_two hq)
  exact monic_eval_weighted_hom q p D S u (two*D) (translatedRelation q p D u δ) s
    (translatedParameter q p D s u δ) hq hD (le_trans Common.one_le_two (doubled_degree D dim))
    hr (translated_parameter_power q p D s u δ hq dim)

omit [CoordinateCoefficients] [MonicCoefficients] in
theorem translated_generator (q p D s u δ : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le two D) :
    Γ ⊢[PRAAx] inst2 packedEvalBody (basis q D one) (translationEmbeddingData q p D s u δ) ≐
      translatedParameter q p D s u δ := by
  let J := two*D
  let r := translatedRelation q p D u δ
  let X := translatedParameter q p D s u δ
  have hJ := le_trans Common.one_le_two (doubled_degree D (le_trans Common.one_le_two hD))
  have hr := translated_relation_lt q p D u δ (le_trans Common.one_le_two hq)
  refine (monic_eval_at q J r s X D _).eqTrans ?_
  refine (monic_eval_basis q J r s X D one hq hJ hr hD).eqTrans ?_
  exact translated_square_power_one q J r s (basis q J one) δ hq hJ hr

theorem translation_split_linear (q p D S u δ s : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le two D) :
    let R := weightedRoot q p u
    let r := translatedRelation q p D u δ
    let x := translationEmbeddingData q p D s u δ
    let y := translatedData q D R S δ
    Γ ⊢[PRAAx] splitCoeffMap packedEvalBody evenRetraction q D R S (two*D) r s x y ⋏
      coeffLinear packedEvalBody evenRetraction q D R S (two*D) r s x y := by
  intro R r x y
  have pos := le_trans Common.one_le_two hq
  have hR := weighted_root_lt q p D u pos (le_trans Common.one_le_two hD)
  have hr := translated_relation_lt q p D u δ pos
  exact translated_split_linear packedEvalBody q D R S r s δ x hq hD hR hr
    (translated_hom q p D S u δ s hq hD) (translated_generator q p D s u δ hq hD)

#print axioms translated_hom
#print axioms translated_generator
#print axioms translation_split_linear

end LeanProofs.IPRA.Algebra.FiniteSeries.MonicCoefficients
