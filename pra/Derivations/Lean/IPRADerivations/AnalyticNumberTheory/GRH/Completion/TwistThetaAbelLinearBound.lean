import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaAbelLinearMass
import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Gaussian.GaussianAbelVariation

/-! Summation by parts for a positive descending weight multiplied by
the positive input index. The complete character prefix is retained
at the terminal endpoint. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaAbelLinearBound

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianAbelVariation (prefixRadius prefix_at weightDifference weight_at positive_variation_bound)
open GaussianEuclideanDistanceName (fraction fraction_represents)
open GaussianPositiveRealArithmetic (positive positive_natural positive_multiply positive_congr)
open GaussianPositiveRadiusFiniteSum (boundBy rowBounds from_embedded_representation add_bound multiply_bound)
open GaussianRationalAbel (productBody dropBody finite_abel_eq)
open GaussianRationalCoefficientScaling (qmul_add)
open GaussianRationalFiniteSum (sum sum_index_congr)
open GaussianRationalHorner (canonical subst_canonical qadd qmul)
open GaussianRationalMetric (qsub subst_qsub)
open GaussianRationalNaturalScale (natScale natScale_as_product natScale_canonical naturalPoint)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalSyntheticDivision (qmul_congr)
open RationalGaussianEmbedding (embed)
open TwistThetaAbelLinearWeight (weighted_drop_bound positive_self)
open TwistThetaAbelLinearMass (linearBody linear_at radius_drop_at dropRadiusBody unweighted_variation_budget)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def sortedDrops (f : PTm 2) (N x : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift N) ⟶
    let i := var 0
    let y := Syn.shift x
    let b := inst2 f (succ i) y
    positive b ⋏ (canonical b ⋏ positive (qsub (inst2 f i y) b)))

ipra_subst sortedDrops [Syn.subst_shift, Syn.shift_subst]

private theorem at_index (f : PTm 2) (N x i : PTm n)
    (rows : Γ ⊢[PRAAx] sortedDrops f N x) (hi : Γ ⊢[PRAAx] lt i N) :
    let b := inst2 f (succ i) x
    Γ ⊢[PRAAx] positive b ⋏ (canonical b ⋏ positive (qsub (inst2 f i x) b)) := by
  intro b
  ipra_specialize rows at i as seen with [hi] using [sortedDrops]
  exact seen

/-- The exact character-weighted Gaussian sum has the two even masses
and the one final even row as its positive majorant, times the
uniform prefix radius. -/
theorem weighted_abel_bound (c f : PTm 2) (N x R E : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hE : Γ ⊢[PRAAx] le one E)
    (prefixes : Γ ⊢[PRAAx] prefixRadius c N x R E)
    (can : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N) ⟶ canonical (inst2 f (var 0) (Syn.shift x))))
    (sorted : Γ ⊢[PRAAx] sortedDrops f N x) :
    let g := linearBody f
    let r := embed (fraction R E)
    Γ ⊢[PRAAx] boundBy (sum (productBody c g) N x)
      (qmul r (qadd (sum f N x) (qadd (sum (shiftBody f) N x) (inst2 f N x)))) := by
  intro g r
  let d := dropRadiusBody f
  let w := inst2 g N x
  let b := inst2 f N x
  have pN := Common.pos_of_one_le hN
  have index := Common.pred_lt pN
  have complete := bound_congr (sum_index_congr c pN.eqSymm (.eqRefl x)) (.eqRefl R) (.eqRefl E)
    (prefix_at c N x R E (pred N) prefixes index)
  have prefixBound := from_embedded_representation _ _ _ _ hE (fraction_represents R E hE) complete
  have boundary := at_index f N x (pred N) sorted index
  have hpos : Γ ⊢[PRAAx] positive b := GaussianPositiveRealArithmetic.positive_congr
    (congrInst2 f pN.eqSymm (.eqRefl x)) boundary.andE₁
  have hcan : Γ ⊢[PRAAx] canonical b := GaussianRationalHorner.canonical_congr
    (congrInst2 f pN (.eqRefl x)) boundary.andE₂.andE₁
  have weigh : Γ ⊢[PRAAx] w ≐ qmul (naturalPoint (succ N)) b := by
    dsimp only [w, g]
    rw [linear_at]
    exact natScale_as_product (succ N) b
  have wPos := positive_congr weigh.eqSymm (positive_multiply _ _ (positive_natural (succ N)) hpos)
  have wCan : Γ ⊢[PRAAx] canonical w := by
    dsimp only [w, g]
    rw [linear_at]
    exact natScale_canonical _ _
  have boundaryBound := multiply_bound _ _ _ _ prefixBound (positive_self w wCan wPos)
  have drops : Γ ⊢[PRAAx] rowBounds (weightDifference g) d N x x := by
    unfold rowBounds
    ipra_enter [hi] with [sorted] using [subst_sortedDrops]
    let i : PTm (n+1) := var 0
    let y := Syn.shift x
    let Δ := lt i (Syn.shift N) :: Γ.map Fm.shift
    have seen : Δ ⊢[PRAAx] sortedDrops f (Syn.shift N) y := sorted
    have oneDrop := at_index f (Syn.shift N) y i seen hi
    dsimp only [g, d]
    rw [weight_at, linear_at, linear_at, radius_drop_at]
    exact weighted_drop_bound (succ i) _ _ oneDrop.andE₂.andE₁ oneDrop.andE₁ oneDrop.andE₂.andE₂
  have variation := positive_variation_bound c g d N x x R E hE prefixes drops
  have combined := add_bound _ _ _ _ boundaryBound variation
  have layout := (qmul_add r w (sum d N x)).eqSymm.eqTrans
    (qmul_congr (.eqRefl r) (unweighted_variation_budget f N x can hcan))
  exact GaussianPositiveRadiusFiniteSum.bound_congr (finite_abel_eq c g x N).eqSymm layout combined

#print axioms weighted_abel_bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaAbelLinearBound
