import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.WeightedSums.GaussianRationalSumMajorant
import IPRADerivations.Analysis.RationalArithmetic.Embeddings.RationalGaussianRealPart
import IPRADerivations.Core.BinderTactics

/-! # Finite norm domination by positive real-axis Gaussian rationals -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianRationalAxisMajorant

open_ipra
open GaussianRationalHorner (qzero)
open GaussianRationalMetric (bounded)
open GaussianRationalReciprocal (bound_congr)
open GaussianPositiveRealArithmetic (positive positiveTerms positive_sum)
open GaussianRationalSumMajorant (majorized majorized_congr
  majorant_bound termsMajorized sum_majorized)
open GaussianRationalFiniteSum (sum sum_canonical)
open RationalGaussianEmbedding (axis axis_roundtrip)
open RationalGaussianRealPart (realBody real_sum embed_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def dominates (u q : PTm n) : Fm PTm n := axis q ⋏ majorized u (fstT q)
ipra_subst dominates

theorem dominates_congr {u v q r : PTm n} (hu : Γ ⊢[PRAAx] u ≐ v) (hq : Γ ⊢[PRAAx] q ≐ r)
    (h : Γ ⊢[PRAAx] dominates u q) : Γ ⊢[PRAAx] dominates v r :=
  .andI (RationalGaussianEmbedding.axis_congr hq h.andE₁)
    (majorized_congr hu (congrFst hq) h.andE₂)

theorem zero_dominated (q : PTm n) (h : Γ ⊢[PRAAx] positive q) :
    Γ ⊢[PRAAx] dominates qzero q := by
  refine .andI h.andE₁ (.andI h.andE₂ ?_)
  have hD := RationalArgmin.denominator_positive (Γ := Γ) (fstT q)
  refine (GaussianRationalMetric.bounded_iff _ ComplexLogarithmRemainder.zeroCode one _ _
    (le_refl one) hD (GaussianRationalHorner.zero_represents one)).iffMpr ?_
  let D := RationalSupMetric.denominatorOf (fstT q)
  have z := (congrMul (.eqRefl (D*D))
    (ComplexLogarithmRemainder.normSq_zero (Γ := Γ))).eqTrans (mul_zero _)
  exact le_congr z.eqSymm (.eqRefl _) (zero_le _)

def rows (f g : PTm 2) (N x y : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift N) ⟶ dominates (inst2 f (var 0) (Syn.shift x)) (inst2 g (var 0) (Syn.shift y)))
ipra_subst rows [Syn.subst_shift, Syn.shift_subst]

theorem row_at (f g : PTm 2) (N x y i : PTm n) (h : Γ ⊢[PRAAx] rows f g N x y)
    (hi : Γ ⊢[PRAAx] lt i N) : Γ ⊢[PRAAx] dominates (inst2 f i x) (inst2 g i y) := by
  apply Prf.impE _ hi
  simpa [rows] using h.allE i

/-- A bound for the sum of real-axis majorants is a bound for the sampled sum. -/
theorem sum_bound (f g : PTm 2) (N x y A D : PTm n) (hD : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] rows f g N x y)
    (hs : Γ ⊢[PRAAx] bounded (sum g N y) A D) :
    Γ ⊢[PRAAx] bounded (sum f N x) A D := by
  have majorant : Γ ⊢[PRAAx] termsMajorized f (realBody g) N x y := by
    ipra_enter [hi] with [h] using [subst_rows]
    simpa only [realBody, inst2, subst_fstT, Syn.shift] using
      (row_at f g (Syn.shift N) (Syn.shift x) (Syn.shift y) (var 0) h hi).andE₂
  have positive : Γ ⊢[PRAAx] positiveTerms g N y := by
    ipra_enter [hi] with [h] using [subst_rows]
    have row := row_at f g (Syn.shift N) (Syn.shift x) (Syn.shift y) (var 0) h hi
    exact .andI row.andE₁ row.andE₂.andE₁
  have read := (GaussianTranslatedNonconstant.recode_eq _ (sum_canonical g N y)).eqSymm.eqTrans
    ((axis_roundtrip _ (positive_sum g N y positive).andE₁).eqTrans (embed_congr (real_sum g N y)))
  exact majorant_bound _ _ A D hD (sum_majorized f (realBody g) N x y majorant)
    (bound_congr read (.eqRefl _) (.eqRefl _) hs)

#print axioms sum_bound

end LeanProofs.IPRA.Analysis.GaussianRationalAxisMajorant
