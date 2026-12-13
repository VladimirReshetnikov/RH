import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullRealCanonical

/-! Scaling a canonical real integer by its factorial weight and
then multiplying by an embedded series coefficient gives exactly
the Gaussian code of the scalar operation used by the rational jet. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 6800

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qmul canonical represents_congr canonical_unique subst_qmul)
open GaussianRootAlgebra (equal_of_values re_scale im_scale)
open GaussianRationalNaturalScale (natScale subst_natScale natScale_canonical natScale_represents)
open GaussianRationalSyntheticDivision (qmul_congr)
open RationalSupMetric (numeratorOf)
open RationalIntegerNormalization (normalize normalize_preserves_value)
open RationalGaussianEmbedding (embed subst_embed canonical_axis_roundtrip embed_canonical
  embed_represents embed_from_representation embed_multiply native)
open ComplexLogarithmRemainder (eval_re_code eval_im_code)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem realInteger_scale (q t : PTm n) (h : Γ ⊢[PRAAx] realInteger q)
    (hc : Γ ⊢[PRAAx] canonical q) :
    Γ ⊢[PRAAx] embed (normalize (ZT.ofNat t*numeratorOf (fstT q)) one) ≐ natScale t q := by
  have rep := natScale_represents t _ _ one (le_refl _)
    (represents_congr (canonical_axis_roundtrip q hc h.andE₂)
      (GaussianRootAlgebra.equal_refl _) (realInteger_denominator q h) (embed_represents (fstT q)))
  refine canonical_unique _ _ _ one (embed_canonical _) (natScale_canonical _ _) (le_refl _)
    (embed_from_representation _ _ _ (normalize_preserves_value _ _ (le_refl _)))
    (represents_congr (.eqRefl _) (equal_of_values ?_ ?_) (.eqRefl _) rep)
  · simp only [re_scale,native,eval_re_code,ZT.toZ_mul,ZT.toZ_ofNat]
  · simp only [im_scale,native,eval_im_code,ZT.toZ_ofNat,Q.mk_zero,map_zero]
    ring

theorem realInteger_term (q t g : PTm n) (h : Γ ⊢[PRAAx] realInteger q)
    (hc : Γ ⊢[PRAAx] canonical q) :
    Γ ⊢[PRAAx] embed (RationalArithmetic.multiply (normalize (ZT.ofNat t*numeratorOf (fstT q)) one) g) ≐
      qmul (natScale t q) (embed g) :=
  (embed_multiply _ _).eqTrans (qmul_congr (realInteger_scale q t h hc) (.eqRefl _))

#print axioms realInteger_scale
#print axioms realInteger_term

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
