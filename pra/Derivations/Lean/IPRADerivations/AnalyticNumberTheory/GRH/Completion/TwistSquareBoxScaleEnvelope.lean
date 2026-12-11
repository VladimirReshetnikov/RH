import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistSquareBoxSampleError
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistSquareScaleEnvelope

/-! A constant real majorant for the two square-box scales. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistSquareBoxScaleEnvelope

open_ipra
open LeanProofs.IPRA.Analysis
open TwistSquareBoxSampleError (scaleRows scale_at scaleParameter)
open GaussianEulerPositiveScalingConstant (nameF)
open GaussianRationalAxisMajorant (dominates rows dominates_congr)
open GaussianRationalSumMajorant (from_representation)
open GaussianRationalMetric (bounded bounded_iff)
open GaussianPositiveRealArithmetic (positiveTerms positive_from_representation)
open RationalGaussianEmbedding (embed embed_axis embed_canonical embed_from_representation
  scalar_recode_represents scalarZero native)
open GaussianEuclideanDistanceName (fraction fraction_represents)
open GaussianRationalFiniteSum (sum)
open GaussianRationalRiemannRefinement (constantBody constant_sum)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def scalePoint : PTm n := embed (fraction (num 4) one)
def majorant : PTm 2 := scalePoint
ipra_subst scalePoint

private theorem at_row (i s : PTm n) : inst2 majorant i s = scalePoint := by
  simp [majorant, inst2, subst_scalePoint]

private theorem point_representation : Γ ⊢[PRAAx]
    GaussianRationalHorner.represents (scalePoint : PTm n) (native (ZT.ofNat (num 4))) one :=
  embed_from_representation _ _ _ (fraction_represents (num 4) one (le_refl one))

theorem positive_rows (s : PTm n) : Γ ⊢[PRAAx] positiveTerms majorant two s := by
  ipra_enter [_hi]
  rw [at_row]
  exact positive_from_representation _ (num 4) one (embed_canonical _) (le_refl _) point_representation

theorem scale_budget (s : PTm n) : Γ ⊢[PRAAx] bounded (sum majorant two s) (num 8) one := by
  have rewrite : Γ ⊢[PRAAx] sum majorant two s ≐ sum constantBody two scalePoint := by
    apply GaussianRationalFiniteSum.sum_congr_bounded
    ipra_enter [_hi]
    rw [at_row]
    exact .eqRefl _
  have value := GaussianRationalNaturalScale.natScale_represents (Γ := Γ) two _ _ one (le_refl one) point_representation
  have read := rewrite.eqTrans (constant_sum scalePoint two)
  refine GaussianRationalReciprocal.bound_congr read.eqSymm (.eqRefl _) (.eqRefl _) ?_
  refine (bounded_iff _ _ _ _ _ (le_refl one) (le_refl one) value).iffMpr ?_
  let a : PTm n := native (ZT.ofNat (num 4))
  have norm : Γ ⊢[PRAAx] ComplexLogarithmRemainder.normSq a ≐ num 4*num 4 := by
    apply deriveNat
    dsimp only [a]
    rw [native, ComplexLogarithmRemainder.normSq_code, ZT.toZ_ofNat, ZT.toZ_ofNat, Q.mk_zero, map_zero]
    ipra_simps
    norm_num
  have normalized := (ComplexLogarithmRemainder.normSq_scale (Γ := Γ) two a).eqTrans (congrMul (.eqRefl _) norm)
  have readRadius : Γ ⊢[PRAAx]
      (one*one)*ComplexLogarithmRemainder.normSq (ComplexLogarithmRemainder.scale two a) ≐ num 8*num 8 :=
    (congrMul (.eqRefl _) normalized).eqTrans (by ipra_ring)
  exact le_congr readRadius.eqSymm (by ipra_ring) (le_refl _)

private theorem dominated_by_scale (q : PTm n) (h : Γ ⊢[PRAAx] bounded q (num 4) one) :
    Γ ⊢[PRAAx] dominates q scalePoint := by
  have t := fraction_represents (Γ := Γ) (num 4) one (le_refl one)
  have r := scalar_recode_represents _ _ _ t
  have e := fst_pair (Γ := Γ) (RationalArithmetic.recode (fraction (num 4) one)) scalarZero
  have repr := GaussianRationalHorner.scalar_congr e.eqSymm (.eqRefl _) (.eqRefl _) r
  exact .andI (embed_axis _)
    (from_representation _ _ (num 4) one (le_refl one)
      (GaussianRationalL1.nonnegative_of_representation _ _ _ (le_refl one) repr) repr h)

/-- The same constant majorant applies to both literal scale samples. -/
theorem original_rows (p k s : PTm n) (hk : Γ ⊢[PRAAx] le two k) :
    Γ ⊢[PRAAx] rows scaleRows majorant two (pairT p k) s := by
  ipra_enter [hi] with [hk]
  let P := Syn.shift p
  let K := Syn.shift k
  let i : PTm (n+1) := var 0
  have e := scale_at (Γ := lt i two :: Γ.map Fm.shift) P K i
  have raw := TwistSquareScaleEnvelope.scale_sample_four P K (succ i) hk (Common.one_le_succ _) hi
  rw [at_row]
  exact dominates_congr e.eqSymm (.eqRefl _) (dominated_by_scale _ raw)

#print axioms original_rows
#print axioms scale_budget

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistSquareBoxScaleEnvelope
