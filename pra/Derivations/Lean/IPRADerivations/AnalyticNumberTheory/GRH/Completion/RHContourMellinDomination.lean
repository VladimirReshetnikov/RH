import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourMellinGrid
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourEnvelope
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderPositiveLaplaceTail
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.WeightedSums.GaussianRationalPositivePadding

/-! Reduce all complex contour estimates to one real sum.
The positive majorant μ need not be the signed weight. The surplus
from replacing a power by a polynomial is summed before passing to
the final, degree-independent bound. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 2000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourMellinDomination

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded)
open GaussianEuclideanDistanceName (fraction)
open GaussianPositiveRadiusFiniteSum (boundBy multiply_bound from_representation)
open GaussianRationalAxisMajorant (dominates dominates_congr dominated_with_error pad rows sum_bound)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalFiniteSum (sum multiplyBody multiply_body_at sum_multiply)
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (bounded qsub)
open GaussianRationalPolynomialExponential (scalarSum)
open GaussianRationalPositivePadding (paddedRows paddedData padded_at padded_bound_one)
open GaussianRationalPowerAlgebra (commute_nested)
open GaussianRationalReciprocal (bounded_product_one_right bound_congr)
open GaussianRationalRoundedPower (distance_mul_left)
open PrimeRemainderDyadicLaplaceQuadrature (Grid nodeNum nodeDen)
open PrimeRemainderPositiveLaplaceExponentialRepresentative (sample_positive sample_canonical)
open PrimeRemainderPositiveLaplaceTail (positive_self_radius)
open RHContourEnvelope (covers size)
open RHContourMellinFactor (residual residual_bound)
open RHContourMellinGrid (ready real_distance)
open RHContourMellinWindow (weight realKernel logNode realSum scaleData scaled scaled_at
  polynomial body rowData value evaluation)
open RationalArgmin (rationalLE)
open WeightedContourRH (chartOrigin)

variable {n : ℕ} {Γ : List (Fm PTm n)} (g : Grid) (μ : PTm 2)

def weights (N x p C E K κ f W y : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift N) ⟶
    let w := weight g (var 0) (Syn.shift x) (Syn.shift p) (Syn.shift C) (Syn.shift E)
      (Syn.shift K) (Syn.shift κ) (Syn.shift f)
    boundBy w (inst2 μ (var 0) (Syn.shift y)) ⋏ bounded w (Syn.shift W) (nodeDen g (Syn.shift x)))

ipra_subst weights [Syn.shift_subst,Syn.subst_shift]

def majorant := paddedRows (multiplyBody (scaled g μ))
def padding (x p C E W y m : PTm n) :=
  paddedData (pairT (radiusPoint two one) (scaleData x p C E y)) (W*num 11) (nodeDen g x*unit m)

ipra_subst padding

private theorem majorant_at (i x p C E W y m : PTm n) :
    Γ ⊢[PRAAx] inst2 (majorant g μ) i (padding g x p C E W y m) ≐
      pad (qmul (radiusPoint two one) (qmul (inst2 μ i y) (realKernel g i x p C E)))
        (W*num 11) (nodeDen g x*unit m) := by
  unfold majorant padding
  ipra_rw [padded_at,multiply_body_at,scaled_at]

private theorem product (i x p C E z w t : PTm n) (hE : Γ ⊢[PRAAx] le one E)
    (low : Γ ⊢[PRAAx] rationalLE (fraction (two*C+one) (two*E)) (fstT z))
    (hw : Γ ⊢[PRAAx] boundBy w t) :
    let r := residual p z (nodeNum g i x) (nodeDen g x) (two*C+one) (two*E)
    let k := realKernel g i x p C E
    Γ ⊢[PRAAx] dominates (qmul w (qmul r k)) (qmul (radiusPoint two one) (qmul t k)) := by
  intro r k
  have hr := residual_bound p z (nodeNum g i x) (nodeDen g x) (two*C+one) (two*E)
    (unit_positive _) (le_add_right _ _) (Common.one_le_mul _ _ Common.one_le_two hE) low
  have br := from_representation r (radiusPoint two one) two one (le_refl _)
    (GaussianPositiveExponentialTermBound.actual_positive_fraction _ _ (le_refl _))
    (GaussianPositiveExponentialOrder.radius_real_representation _ _ (le_refl _)) hr
  have bk := positive_self_radius (Γ := Γ) k (sample_positive _ _ _ _ _) (sample_canonical _ _ _ _ _)
  have h := multiply_bound _ _ _ _ br (multiply_bound _ _ _ _ hw bk)
  exact dominates_congr (commute_nested _ _ _) (.eqRefl _)
    (.andI h.andE₁.andE₁ (.andI h.andE₁.andE₂ h.andE₂))

theorem dominated_rows (N x d M L m p C E K κ f W y r0 z : PTm n)
    (grid : Γ ⊢[PRAAx] ready g N x d M L m)
    (hp : Γ ⊢[PRAAx] le m p) (hE : Γ ⊢[PRAAx] le one E)
    (hz : Γ ⊢[PRAAx] bounded (qsub z r0) M one)
    (low : Γ ⊢[PRAAx] rationalLE (fraction (two*C+one) (two*E)) (fstT (qsub z r0)))
    (hw : Γ ⊢[PRAAx] weights g μ N x p C E K κ f W y) :
    Γ ⊢[PRAAx] rows (body g) (majorant g μ) N (rowData d x p C E K κ f r0 z)
      (padding g x p C E W y m) := by
  ipra_enter [hi] with [grid,hp,hE,hz,low,hw]
  ipra_scope i sh Δ shifting [N,x,d,M,L,m,p,C,E,K,κ,f,W,y,r0,z]
  ipra_specialize hw at i as w with [hi] using [weights]
  have h := real_distance g N' i x' d' M' L' m' C' E' p' r0' z' grid hi hp hE hz low
  have hb : Δ ⊢[PRAAx] le one (nodeDen g x') := unit_positive _
  have near := distance_mul_left hb (unit_positive m') w.andE₂ h
  have dom := product g i x' p' C' E' _ _ _ hE low w.andE₁
  exact dominates_congr (RHContourMellinWindow.row_at g i d' x' p' C' E' K' κ' f' r0' z').eqSymm
    (majorant_at g μ i x' p' C' E' W' y' m').eqSymm
    (dominated_with_error _ _ _ _ _ (Common.one_le_mul _ _ hb (unit_positive m')) near dom)

theorem majorant_bound (N x m p C E W y B : PTm n)
    (paid : Γ ⊢[PRAAx] le (N*(W*num 11)) (nodeDen g x*unit m))
    (real : Γ ⊢[PRAAx] bounded (realSum g μ N x p C E y) B one) :
    Γ ⊢[PRAAx] bounded (sum (majorant g μ) N (padding g x p C E W y m)) (two*B+one) one := by
  have base := bounded_product_one_right (le_refl _) (radius_bounded two one (le_refl _)) real
  exact padded_bound_one _ _ _ _ _ _ (Common.one_le_mul _ _ (unit_positive _) (unit_positive m)) paid
    (bound_congr (sum_multiply _ _ _ _).eqSymm (.eqRefl _) (.eqRefl _) base)

/-- A real majorant at a fixed abscissa controls the entire contour band. -/
theorem contour (J H N x d L m p C E K κ f W y B : PTm n)
    (grid : Γ ⊢[PRAAx] ready g N x d (size J H) L m)
    (hp : Γ ⊢[PRAAx] le m p) (hE : Γ ⊢[PRAAx] le one E)
    (hw : Γ ⊢[PRAAx] weights g μ N x p C E K κ f W y)
    (paid : Γ ⊢[PRAAx] le (N*(W*num 11)) (nodeDen g x*unit m))
    (real : Γ ⊢[PRAAx] bounded (realSum g μ N x p C E y) B one) :
    Γ ⊢[PRAAx] covers J C E H (polynomial g d N x p C E K κ f (chartOrigin J)) (two*B+one) := by
  have cap := majorant_bound g μ N x m p C E W y B paid real
  unfold covers
  ipra_enter [hz,low] with [grid,hp,hE,hw,cap]
  ipra_scope z sh Δ shifting [J,H,N,x,d,L,m,p,C,E,K,κ,f,W,y,B]
  have h := dominated_rows g μ N' x' d' (size J' H') L' m' p' C' E' K' κ' f' W' y'
    (chartOrigin J') z grid hp hE hz low hw
  exact bound_congr (evaluation g d' N' x' p' C' E' K' κ' f' (chartOrigin J') z).eqSymm
    (.eqRefl _) (.eqRefl _) (sum_bound _ _ _ _ _ _ _ (le_refl _) h cap)

#print axioms dominated_rows
#print axioms majorant_bound
#print axioms contour

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourMellinDomination
