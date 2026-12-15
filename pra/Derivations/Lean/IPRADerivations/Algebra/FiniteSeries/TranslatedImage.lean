import IPRADerivations.Algebra.FiniteSeries.TranslatedRetraction
import IPRADerivations.Algebra.FiniteSeries.EvenLinear

/-! # The projection annihilates γ times the image of the base

For normalized base vectors the embedding evaluates the vector at δ + γ².
Each term of this evaluation has degree below D in δ + γ², so multiplication
by γ produces only odd powers of degree below 2D. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries.MonicCoefficients

open_ipra
open Coefficients
open LeanProofs.IPRA.Algebra.FiniteAlgebra (doubled_degree)
open LeanProofs.IPRA.Algebra.FiniteAlgebra.MonicBasis (basis subst_basis)

variable [Coefficients] [ModularCoefficients] [CoordinateCoefficients] [MonicCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}


theorem even_odd_translated_eval (q D R S r s U δ V : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D)
    (hr : Γ ⊢[PRAAx] lt r (pw q (two*D))) :
    let Y := basis q (two*D) one
    Γ ⊢[PRAAx] inst2 evenRetraction
      (coeffMul q (two*D) r s Y (packedEval q (two*D) r s (translatedSquare q (two*D) r s Y δ) D V))
      (evenData q D R S U) ≐ coeffZero q D := by
  have pos := le_trans Common.one_le_two hq
  have hJ := Common.one_le_two_mul D hD
  have add := even_additive q D R S U pos
  have scale := even_scale q D R S U pos
  refine map_action_zero evenRetraction packedEvalTerm _ _ _ _ _ _ _ _ _ pos add ?_
  ipra_enter [hi] with [hq,pos,hD,hJ,hr,add,scale] using [subst_crossData,subst_translatedSquare,
    subst_evenData,subst_basis,subst_coeffAdditive,subst_homNatScale,pw]
  refine (congrInst2 evenRetraction (mul_pair_congr _ _ _ _ (.eqRefl _)
    (monic_eval_term _ _ _ _ _ _ _)) (.eqRefl _)).eqTrans ?_
  refine map_action_scale_zero _ _ _ _ _ _ _ _ _ _ pos hJ scale ?_
  refine map_odd_translated_power _ _ _ _ _ _ _ _ _ _ hq hJ hr add scale ?_
  ipra_enter [hj] with [hq,hD,hr,hi] using [subst_evenData,subst_basis,pw]
  exact odd_power _ _ _ _ _ _ _ _ hq hD hr (lt_of_lt_of_le hj hi)

theorem even_kills_translated_image (f : PTm 2) (q D R S r s U δ x : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le two D)
    (hR : Γ ⊢[PRAAx] lt R (pw q D)) (hr : Γ ⊢[PRAAx] lt r (pw q (two*D)))
    (hom : Γ ⊢[PRAAx] coeffHom f q D R S q (two*D) r s x)
    (hx : Γ ⊢[PRAAx] inst2 f (basis q D one) x ≐
      translatedSquare q (two*D) r s (basis q (two*D) one) δ) :
    Γ ⊢[PRAAx] killsImage f evenRetraction q D (two*D) r s x (evenData q D R S U)
      (basis q (two*D) one) := by
  unfold killsImage
  ipra_enter [fixed] with [hq,hD,hR,hr,hom,hx] using [subst_inst2,subst_coeffScale,
    subst_coeffMul,subst_coeffZero,subst_coeffHom,subst_evenData,subst_basis,subst_translatedSquare,pw]
  ipra_scope V sh Δ shifting [q,D,R,S]
  have d := le_trans Common.one_le_two hD
  have self := (monic_eval_self q' D' R' S' V hq hD hR).eqTrans fixed
  have eval := (congrInst2 f self.eqSymm (.eqRefl _)).eqTrans
    (map_monic_eval f _ _ _ _ _ _ _ _ _ _ _ hq d hR (Common.one_le_two_mul _ d) hr hom)
  refine (congrInst2 evenRetraction (mul_pair_congr _ _ _ _ (.eqRefl _) eval) (.eqRefl _)).eqTrans ?_
  ipra_rw [hx] using [subst_inst2,subst_coeffMul,subst_packedEval]
  exact even_odd_translated_eval _ _ _ _ _ _ _ _ _ hq d hr

theorem translated_split_linear (f : PTm 2) (q D R S r s δ x : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le two D)
    (hR : Γ ⊢[PRAAx] lt R (pw q D)) (hr : Γ ⊢[PRAAx] lt r (pw q (two*D)))
    (hom : Γ ⊢[PRAAx] coeffHom f q D R S q (two*D) r s x)
    (hx : Γ ⊢[PRAAx] inst2 f (basis q D one) x ≐
      translatedSquare q (two*D) r s (basis q (two*D) one) δ) :
    Γ ⊢[PRAAx] splitCoeffMap f evenRetraction q D R S (two*D) r s x (translatedData q D R S δ) ⋏
      coeffLinear f evenRetraction q D R S (two*D) r s x (translatedData q D R S δ) := by
  have pos := le_trans Common.one_le_two hq
  have d := le_trans Common.one_le_two hD
  have hJ := doubled_degree D d
  let U := generatorDifference q D R S δ
  have add := even_additive q D R S U pos
  have scale := even_scale q D R S U pos
  have ret := translated_retraction f q D R S r s δ x hq hD hR hr hom hx
  have kill := even_kills_translated_image f q D R S r s U δ x hq hD hR hr hom hx
  refine .andI (.andI (le_trans Common.one_le_two hJ) (.andI hr (.andI hom (.andI ret scale)))) ?_
  exact monic_linear_of_square f evenRetraction _ _ _ _ _ _ _ _ _ U hq d hR hJ hr hom
    (map_translated_difference f _ _ _ _ _ _ _ _ _ _ _ hq d hR (le_trans Common.one_le_two hJ) hr hom hx)
    add scale ret kill

#print axioms translated_split_linear
#print axioms even_odd_translated_eval
#print axioms even_kills_translated_image

end LeanProofs.IPRA.Algebra.FiniteSeries.MonicCoefficients
