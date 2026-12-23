import IPRADerivations.Algebra.DividedPowers.MonicRoot
import IPRADerivations.Algebra.DividedPowers.SeriesTwistMap
import IPRADerivations.Algebra.FiniteSeries.QuadraticSeeds
import IPRADerivations.Algebra.FiniteSeries.TranslatedEmbedding

/-! # A twist in the translated extension of the parameter ring

The curve uses X = Y² + δ. Its speed uses the corrected root α with
α² = −δ. A primitive element of the quadratic field supplies the two
scalar coordinates of the speed and the inverse of its norm. -/

set_option autoImplicit false
set_option maxHeartbeats 2700000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Algebra.DividedPowers.Cleared

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra.FiniteAlgebra (doubled_degree)
open LeanProofs.IPRA.Algebra.FiniteAlgebra.MonicBasis (basis subst_basis)
open LeanProofs.IPRA.Algebra.PolynomialWords (noRoot noRoot_not_dvd weightedRoot subst_weightedRoot weighted_root_lt)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic (primePowerInverse subst_primePowerInverse)
open Coefficients MonicCoefficients
open TableRing (monicRoot subst_monicRoot monic_root)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def translatedCurveTwist (p k D S u δ t d a h : PTm n) :=
  let q := pw p k
  let J := two*D
  let r := translatedRelation q p D u δ
  let y := translationEmbeddingData q p D t u δ
  let G := WordField.maximal p two (rem δ p)
  let l := rem G p
  let m := coef p G one
  let g := primePowerInverse p one (mixedNorm δ l m)
  let Z := mixedSpeed q J r t l m (monicRoot p k D t u δ)
  let X := basis q D one
  integralTwist p k J r t d two (coeffLift p k J r t Z) g
    (jetMap packedEvalBody (succ d) y (curveSeries p k D (weightedRoot q p u) S X d a h))

omit [Coefficients] in
ipra_subst translatedCurveTwist [pw,subst_translatedRelation,subst_translationEmbeddingData,
  WordField.subst_maximal,subst_coef,subst_primePowerInverse,subst_mixedNorm,subst_mixedSpeed,
  subst_monicRoot,subst_basis,subst_integralTwist,subst_coeffLift,subst_jetMap,subst_curveSeries,
  subst_weightedRoot,rem,two]

variable [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]

theorem translated_curve_twist (p k D S u δ t d a h : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le one k) (hD : Γ ⊢[PRAAx] le two D)
    (odd : Γ ⊢[PRAAx] rem p two ≐ one) (miss : Γ ⊢[PRAAx] noRoot p δ)
    (twist : Γ ⊢[PRAAx] translatedCurveTwist p k D S u δ t d a h) :
    let q := pw p k
    let J := two*D
    let r := translatedRelation q p D u δ
    let y := translationEmbeddingData q p D t u δ
    let G := WordField.maximal p two (rem δ p)
    let l := rem G p
    let m := coef p G one
    let g := primePowerInverse p one (mixedNorm δ l m)
    let Z := mixedSpeed q J r t l m (monicRoot p k D t u δ)
    let X := translatedParameter q p D t u δ
    Γ ⊢[PRAAx] neg (dvd p g) ⋏ inverseNormResidue p k J r t Z g (inverseNormError p k J r t Z g) ⋏
      integralTwist p k J r t d two (coeffLift p k J r t Z) g
        (curveSeries p k J r t X d (inst2 packedEvalBody a y) (inst2 packedEvalBody h y)) := by
  intro q J r y G l m g Z X
  have hq := le_trans hp.andE₁ (le_base_pw hk)
  have pos := le_trans Common.one_le_two hq
  have dim := le_trans Common.one_le_two hD
  have hJ := le_trans Common.one_le_two (doubled_degree D dim)
  have hr := translated_relation_lt q p D u δ pos
  have unit := noRoot_not_dvd (le_trans Common.one_le_two hp.andE₁) miss
  have root := monic_root p k D t u δ hp hk dim odd unit
  have seeds := quadratic_seeds hp hk hJ hr miss root.andE₁ root.andE₂
  ipra_rcases seeds as ⟨_,_,hg,_,residue,_⟩
  refine .andI hg (.andI residue ?_)
  have moved := jet_map_curve_series_at packedEvalBody p k D (weightedRoot q p u) S J r t y
    (basis q D one) X d a h hq dim (weighted_root_lt q p D u pos dim) hJ hr
    (translated_hom q p D S u δ t hq hD) (translated_generator q p D t u δ hq hD)
  exact integral_twist_congr p k J r t d two g (.eqRefl _) moved twist

#print axioms subst_translatedCurveTwist
#print axioms translated_curve_twist

end LeanProofs.IPRA.Algebra.DividedPowers.Cleared
