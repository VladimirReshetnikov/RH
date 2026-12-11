import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistSquareBoxSampleError
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistSquareBoxScaleEnvelope
import IPRADerivations.Core.OrderTactics

/-!
# Finite reciprocal budget for the square-odd-part branch

A high enough original row clock absorbs the factor-prefix surcharge
and the exact sum of the uniform sampling allowances. The resulting
radius depends only on the inverse gap and a scale bound.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistSquareBoxBudget

open_ipra
open LeanProofs.IPRA.Analysis
open TwistSquareBoxSampleError (pairRows pairParam scaleRows costRows factorData surrogateParam uniform_error)
open TwistSquareDirichletChart (prefixNumerator prefix_source)
open TwistSquarePairBox (boxSize)
open TwistSquarePairIndex (pairSize)
open TwistSquarePairReindex (squareRows)
open TwistSquareFactorBoxSurrogate (pairBody occupied_product_majorant)
open TwistSquareFactorBoxMajorant (productRows)
open TwistSquareFactorBoxDiscrepancy (square_sum_bound_with_error)
open TwistReciprocalEnvelope (reciprocalRows majorantRows majorantData row_dominated
  subst_majorantData subst_reciprocalData positive_majorant_rows majorant_prefix_budget)
open GaussianRationalAxisMajorant (rows)
open GaussianPositiveRealArithmetic (positiveTerms)
open GaussianRationalMetric (bounded)
open GaussianRationalFiniteSum (sum)
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono)
open LeanProofs.IPRA.Foundations.FiniteQueryDemand (finiteMaximum)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def errorCost (k N : PTm n) : PTm n := boxSize N*finiteMaximum costRows (boxSize N) (pairT k N)
def clockCost (k N : PTm n) : PTm n := num 5*(two*N)+errorCost k N
def clock (k N p : PTm n) : PTm n := GaussianFastValueCut.exponent (clockCost k N) p

private theorem prefix_real : Γ ⊢[PRAAx] ZT.eq
    (ComplexLogarithmRemainder.im (prefixNumerator : PTm n)) (ZT.ofNat zero) := by
  apply ZT.derive
  simp [prefixNumerator, GaussianRootAlgebra.im_scale, GaussianRootAlgebra.im_one, ZT.toZ_ofNat, Q.mk_zero, map_zero]

private theorem factor_dominated (p k N : PTm n) (hk : Γ ⊢[PRAAx] le two k) :
    Γ ⊢[PRAAx] rows reciprocalRows majorantRows (two*N)
      (factorData p k) (majorantData p prefixNumerator one (two*k) k) := by
  ipra_enter [_hi] with [hk] using [TwistSquareBoxSampleError.subst_factorData, subst_majorantData]
  let k' := Syn.shift k
  exact row_dominated (Syn.shift p) prefixNumerator one (two*k') k' (var 0) (prefix_source k' hk) prefix_real

/-- The original samples satisfy the gap-only bound once both finite
precision charges fit within one output unit. -/
theorem square_weight_bound (scaleMajorant : PTm 2) (p k N s C : PTm n)
    (hk : Γ ⊢[PRAAx] le two k) (hN : Γ ⊢[PRAAx] le one N)
    (hFactor : Γ ⊢[PRAAx] le (num 5*(two*N)) (unit p))
    (hError : Γ ⊢[PRAAx] le (errorCost k N) (unit p))
    (scaleBound : Γ ⊢[PRAAx] bounded (sum scaleMajorant two s) C one)
    (scalePositive : Γ ⊢[PRAAx] positiveTerms scaleMajorant two s)
    (scaleDom : Γ ⊢[PRAAx] rows scaleRows scaleMajorant two (pairT p k) s) :
    Γ ⊢[PRAAx] bounded (sum (squareRows pairRows) (pairSize N) (pairT N (pairParam p k N)))
      (((C*(two+two*k))*(two+two*k))*(two+two*k)+one) one := by
  let G := two+two*k
  let P := ((C*G)*G)*G
  let H := unit p
  let T : PTm n := ((one*one)*one)*one
  let J := finiteMaximum costRows (boxSize N) (pairT k N)
  let y := majorantData p prefixNumerator one (two*k) k
  let sur := pairBody (productRows scaleRows reciprocalRows)
  have hp : Γ ⊢[PRAAx] le one H := unit_positive p
  have hB := Common.one_le_two_mul N hN
  have hs := prefix_source k hk
  have hK := le_trans Common.one_le_two hk
  have pre := majorant_prefix_budget p (two*N) prefixNumerator one (two*k) k hs hB
  have hPre : Γ ⊢[PRAAx] bounded (sum majorantRows (two*N) y) G one := by
    refine bounded_radius_mono _ _ _ _ _ hp (le_refl one) ?_ pre
    ipra_le! with [hFactor] using [G, H]
  have factRows := factor_dominated p k N hk
  have onBox := occupied_product_majorant scaleRows reciprocalRows scaleMajorant majorantRows
    N (pairT p k) (factorData p k) s y hN scaleDom factRows
  have positive := positive_majorant_rows p (two*N) prefixNumerator one (two*k) k hs prefix_real
  have near := uniform_error p k N hK hN
  have main : Γ ⊢[PRAAx] bounded (sum (squareRows pairRows) (pairSize N) (pairT N (pairParam p k N)))
      (boxSize N*J*T+P*H) (H*T) :=
    square_sum_bound_with_error pairRows sur scaleMajorant majorantRows
      N (pairParam p k N) (pairT N (surrogateParam p k N)) s y C one G one J H hN
      (le_refl one) (le_refl one) hp scaleBound hPre scalePositive positive onBox near
  have hT : Γ ⊢[PRAAx] le one T := by ipra_le! using [T]
  have denom := GaussianRationalHorner.positive_product H T hp hT
  refine bounded_radius_mono _ _ _ _ _ denom (le_refl one) ?_ main
  change Γ ⊢[PRAAx] le ((boxSize N*J*T+P*H)*one) ((P+one)*(H*T))
  have widen := add_le_add_right (P*H) (show Γ ⊢[PRAAx] le (boxSize N*J) H from hError)
  exact le_congr (by dsimp only [T]; ipra_ring) (by dsimp only [T]; ipra_ring) widen

theorem clock_pays (k N p : PTm n) :
    Γ ⊢[PRAAx] le (num 5*(two*N)) (unit (clock k N p)) ⋏
      le (errorCost k N) (unit (clock k N p)) := by
  have h := GaussianFastValueCut.query_budget (Γ := Γ) (clockCost k N) p
  have useful : Γ ⊢[PRAAx] le (clockCost k N) (unit (clock k N p)) :=
    le_trans (le_congr (by ipra_ring) (.eqRefl _) (mul_le_mul_left _ (unit_positive p))) h
  exact .andI (le_trans (le_add_right _ _) useful) (le_trans (le_add_left _ _) useful)

/-- The two original scale rows have combined radius eight. -/
theorem original_square_weight_bound (p k N : PTm n)
    (hk : Γ ⊢[PRAAx] le two k) (hN : Γ ⊢[PRAAx] le one N)
    (hFactor : Γ ⊢[PRAAx] le (num 5*(two*N)) (unit p))
    (hError : Γ ⊢[PRAAx] le (errorCost k N) (unit p)) :
    Γ ⊢[PRAAx] bounded (sum (squareRows pairRows) (pairSize N) (pairT N (pairParam p k N)))
      (((num 8*(two+two*k))*(two+two*k))*(two+two*k)+one) one := by
  exact square_weight_bound TwistSquareBoxScaleEnvelope.majorant p k N zero (num 8) hk hN hFactor hError
    (TwistSquareBoxScaleEnvelope.scale_budget zero) (TwistSquareBoxScaleEnvelope.positive_rows zero)
    (TwistSquareBoxScaleEnvelope.original_rows p k zero hk)

theorem original_square_weight_bound_at_clock (k N p : PTm n)
    (hk : Γ ⊢[PRAAx] le two k) (hN : Γ ⊢[PRAAx] le one N) :
    let t := clock k N p
    Γ ⊢[PRAAx] bounded (sum (squareRows pairRows) (pairSize N) (pairT N (pairParam t k N)))
      (((num 8*(two+two*k))*(two+two*k))*(two+two*k)+one) one :=
  original_square_weight_bound (clock k N p) k N hk hN (clock_pays k N p).andE₁ (clock_pays k N p).andE₂

#print axioms original_square_weight_bound_at_clock

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistSquareBoxBudget
