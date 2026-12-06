import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicEmbeddingSlackStage
import IPRADerivations.Analysis.Polynomials.RootFinding.Characteristic.GaussianCharacteristicDeterminantRootReceiver

/-! # Cofinal sampled embeddings give an exact bound on the original norm -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalMonicEmbeddingCofinalCap

open_ipra
open GaussianCharacteristicDeterminantProduct (rootProductBounds)
open GaussianCharacteristicRootSlackProduct (productSlack subst_productSlack)
open GaussianCoefficientNameBounds (unit subst_unit)
open GaussianPolynomialMonicNorm (input)
open GaussianRationalFiniteUpperProduct (factorsBounded subst_factorsBounded)
open GaussianRationalMetric (bounded)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalSeparatedDeflation (separation subst_separation)
open GaussianRationalSlackRemoval (allSlack slack_removal)
open GaussianRationalVariableHornerBudget (denominator)
open GaussianScalarListedDiagonal (listBody)
open RationalGaussianEmbedding (embed)
open RationalMonicEmbeddingDiagonal (sampledValues subst_sampledValues)
open RationalMonicEmbeddingSlackStage (norm_slack_of_approximate_values)
open RationalMonicEmbeddingStageCap (correctionList sampleError)
open RationalMonicEmbeddingUniformResidual (rootRows subst_rootRows)
open RationalMonicScalarNorm (norm norm_embedding embeddedMatrix)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "length" => Foundations.SequenceComposition.length

ipra_subst correctionList [GaussianPolynomialMultiplicationResidualBound.subst_leadingRows,
  GaussianPolynomialMultiplicationMatrix.subst_data, RationalMonicVandermondeResidual.subst_coefficientRows]
ipra_subst sampleError [subst_correctionList, GaussianCharacteristicSensitivity.subst_sensitivity,
  GaussianRationalVariableHornerBudget.subst_size]

/-- Each request returns the literal monic root list and the positive
denominator used for its original polynomial residual. -/
def embeddingStageReady (f : PR 2) (x F G m R A U V J K E t : PTm n) : Fm PTm n :=
  let L := fstT (ap2 f t x)
  let B := sndT (ap2 f t x)
  (length L ≐ m) ⋏ (le one B ⋏ (rootRows F m L R A B ⋏ (separation L J ⋏
    (factorsBounded listBody m (sampledValues G m L) (U*unit t+K*V) (V*unit t) ⋏
      le (sampleError F G m R A (U+K*V) J*unit t) (E*(B*denominator (correctionList F G m)))))))

def embeddingCofinal (f : PR 2) (x F G m R A U V J K E : PTm n) : Fm PTm n := .all
  (embeddingStageReady f (Syn.shift x) (Syn.shift F) (Syn.shift G) (Syn.shift m)
    (Syn.shift R) (Syn.shift A) (Syn.shift U) (Syn.shift V) (Syn.shift J) (Syn.shift K) (Syn.shift E) (var 0))

ipra_subst embeddingStageReady [Foundations.SequenceComposition.subst_length, subst_correctionList,
  subst_sampleError, subst_rootRows, subst_separation, subst_factorsBounded, subst_sampledValues,
  subst_unit, GaussianRationalVariableHornerBudget.subst_denominator]
ipra_subst embeddingCofinal [Syn.subst_shift, Syn.shift_subst, subst_embeddingStageReady]

private theorem stage_at (f : PR 2) (x F G m R A U V J K E t : PTm n)
    (h : Γ ⊢[PRAAx] embeddingCofinal f x F G m R A U V J K E) :
    Γ ⊢[PRAAx] embeddingStageReady f x F G m R A U V J K E t := by
  simpa only [embeddingCofinal, subst_embeddingStageReady, Syn.inst_zero, Syn.subst_inst_shift, Syn.subst_var] using h.allE t

/-- The exact norm bound follows from the ordinary cofinal sample
predicate, with the dyadic slack removed in iPRA. -/
theorem norm_bound_of_cofinal_embeddings (f : PR 2) (x F G m R A U V J K E : PTm n)
    (h : Γ ⊢[PRAAx] input F G m zero zero)
    (hR : Γ ⊢[PRAAx] le one R) (hV : Γ ⊢[PRAAx] le one V) (hJ : Γ ⊢[PRAAx] le one J)
    (stages : Γ ⊢[PRAAx] embeddingCofinal f x F G m R A U V J K E) :
    Γ ⊢[PRAAx] bounded (embed (norm F G m)) (pw U m) (pw V m) := by
  apply slack_removal _ _ _ (E+productSlack U V K m) (pw_one_le hV m)
  refine .allI ?_
  let sh (a : PTm n) := Syn.shift a
  let Δ := Γ.map Fm.shift
  let t : PTm (n+1) := var 0
  let L := fstT (ap2 f t (sh x))
  let B := sndT (ap2 f t (sh x))
  have h' : Δ ⊢[PRAAx] input (sh F) (sh G) (sh m) zero zero := by
    simpa only [Δ, sh, Fm.shift, Syn.shift, GaussianPolynomialMonicNorm.subst_input, PTm.subst_zero] using h.shift
  have st : Δ ⊢[PRAAx] embeddingCofinal f (sh x) (sh F) (sh G) (sh m) (sh R) (sh A)
      (sh U) (sh V) (sh J) (sh K) (sh E) := by
    simpa only [Δ, sh, Fm.shift, Syn.shift, subst_embeddingCofinal] using stages.shift
  have now := stage_at f (sh x) (sh F) (sh G) (sh m) (sh R) (sh A) (sh U) (sh V) (sh J) (sh K) (sh E) t st
  have near := norm_slack_of_approximate_values (sh F) (sh G) (sh m) L (sh R) (sh A) B (sh U) (sh V)
    (sh J) (sh K) (sh E) t h' now.andE₁ (Order.shift_one_le hR) now.andE₂.andE₁
    (Order.shift_one_le hV) (Order.shift_one_le hJ) now.andE₂.andE₂.andE₁ now.andE₂.andE₂.andE₂.andE₁
    now.andE₂.andE₂.andE₂.andE₂.andE₁ now.andE₂.andE₂.andE₂.andE₂.andE₂
  simpa only [Δ, sh, t, Syn.shift, RationalGaussianEmbedding.subst_embed, RationalMonicScalarNorm.subst_norm,
    subst_ap2, PTm.subst_add, subst_productSlack] using near

/-- Supply the degree-powered archimedean factor of the existing
full-rank height receiver at its original characteristic clocks. -/
theorem root_product_bound_of_cofinal_embeddings (f : PR 2) (x F G m R A U V J K E : PTm n)
    (h : Γ ⊢[PRAAx] input F G m zero zero)
    (hR : Γ ⊢[PRAAx] le one R) (hV : Γ ⊢[PRAAx] le one V) (hJ : Γ ⊢[PRAAx] le one J)
    (stages : Γ ⊢[PRAAx] embeddingCofinal f x F G m R A U V J K E) :
    Γ ⊢[PRAAx] rootProductBounds (embeddedMatrix F G m) m (pw U m) (pw V m) one :=
  GaussianCharacteristicDeterminantRootReceiver.root_product_bounds_of_determinant _ _ _ _
    h.andE₁ (pw_one_le hV m)
    (bound_congr (norm_embedding F G m) (.eqRefl _) (.eqRefl _)
      (norm_bound_of_cofinal_embeddings f x F G m R A U V J K E h hR hV hJ stages))

end LeanProofs.IPRA.Analysis.RationalMonicEmbeddingCofinalCap
