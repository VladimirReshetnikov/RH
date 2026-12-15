import IPRADerivations.Algebra.FiniteSeries.QuadraticEmbedding
import IPRADerivations.Algebra.FiniteSeries.TranslatedEmbedding
import IPRADerivations.Algebra.FiniteSeries.QuarticEmbedding

/-! # A split extension with X = Z⁴ + δ

First express X as Y² + δ, then Y as Z². The two even
coefficient retractions in reverse order give a left inverse
linear over the original coefficient algebra. -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries.MonicCoefficients

open_ipra
open Coefficients
open LeanProofs.IPRA.Algebra.FiniteAlgebra (doubled_degree)
open LeanProofs.IPRA.Algebra.PolynomialWords (weightedRoot subst_weightedRoot)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def fourthRelation (q p D s u δ : PTm n) :=
  squarePacket q (two*D) (translatedRelation q p D u δ) s zero
omit [Coefficients] in
ipra_subst fourthRelation [subst_squarePacket,subst_translatedRelation]

def fourthParameter (q p D s t u δ : PTm n) :=
  let J := two*D
  let T := fourthRelation q p D s u δ
  translatedSquare q (two*J) T t (squareParameter q J T t zero) δ
omit [Coefficients] in
ipra_subst fourthParameter [subst_translatedSquare,subst_fourthRelation,subst_squareParameter]

def fourthData (q p D s t u δ : PTm n) :=
  pairT (translationEmbeddingData q p D s u δ)
    (squareData q (two*D) (translatedRelation q p D u δ) s t zero)
omit [Coefficients] in
ipra_subst fourthData [subst_translationEmbeddingData,subst_squareData,subst_translatedRelation]

def fourthReturn (q p D S s u δ : PTm n) :=
  pairT (translatedData q (two*D) (translatedRelation q p D u δ) s zero)
    (translatedData q D (weightedRoot q p u) S δ)
omit [Coefficients] in
ipra_subst fourthReturn [subst_translatedData,subst_translatedRelation,subst_weightedRoot]

theorem fourth_relation_lt (q p D s u δ : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] lt (fourthRelation q p D s u δ) (pw q (two*(two*D))) :=
  square_relation_lt _ _ _ _ hq

theorem fourth_split_linear [ModularCoefficients] [CoordinateCoefficients] [MonicCoefficients] (q p D S s t u δ : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le two D) :
    let R := weightedRoot q p u
    let J := two*D
    let r := translatedRelation q p D u δ
    let T := squarePacket q J r s zero
    let x := fourthData q p D s t u δ
    let y := fourthReturn q p D S s u δ
    Γ ⊢[PRAAx] splitCoeffMap quarticEmbedding quarticRetraction q D R S (two*J) T t x y ⋏
      coeffLinear quarticEmbedding quarticRetraction q D R S (two*J) T t x y ⋏
      homNatScale quarticEmbedding q D q (two*J) x := by
  intro R J r T x y
  have pos := le_trans Common.one_le_two hq
  have hJ := doubled_degree D (le_trans Common.one_le_two hD)
  have a := translation_split_linear q p D S u δ s hq hD
  have b := square_split_linear q J r s t zero hq hJ (translated_relation_lt _ _ _ _ _ pos)
  have c := monic_eval_scales q J r s (translatedParameter q p D s u δ) D pos
  have e := monic_eval_scales q (two*J) T t (squareParameter q J T t zero) J pos
  exact .andI (split_coeff_chain _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ a.andE₁ b.andE₁
    (hom_nat_scale_at _ _ _ _ _ _ one c))
    (.andI (coeff_chain_linear _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ a.andE₂ b.andE₂)
      (coeff_chain_scale _ _ _ _ _ _ _ _ _ _ c e))

#print axioms fourth_relation_lt
#print axioms fourth_split_linear

end LeanProofs.IPRA.Algebra.FiniteSeries.MonicCoefficients
