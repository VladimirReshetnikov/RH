import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistSquareBoxBudget
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.WeightedSums.GaussianRationalPositivePadding

/-!
# Positive square-pair majorant including the observation allowance

The positive product box pays the complete square contribution and
retains one extra unit of the row clock for comparison with a named
positive bound.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistSquareReciprocalMajorant

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalAxisMajorant (dominates dominates_congr dominated_with_error rows row_at)
open GaussianRationalPositivePadding (paddedRows paddedData padded_at padded_bound_one)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono_same)
open GaussianRationalFiniteSum (sum)
open GaussianRationalPowerDifference (distance_refl_zero)
open GaussianRationalHorner (qzero)
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono)
open GaussianPositiveRealArithmetic (positiveTerms)
open TwistSquarePairBox (boxSize subst_boxSize)
open TwistSquarePairIndex (pairSize backward subst_pairSize subst_backward)
open TwistSquarePairReindex (boxRows box_empty)
open TwistSquareFactorBoxMajorant (productRows boxData box_rows_dominated box_bound)
open TwistSquareFactorBoxSurrogate (pairBody occupied_product_majorant)
open TwistSquareBoxSampleError (pairRows pairParam scaleRows factorData surrogateParam costRows uniform_error)
open TwistSquareBoxBudget (factor_dominated)
open TwistSquareDirichletChart (prefixNumerator prefix_source)
open TwistReciprocalEnvelope (reciprocalRows majorantData majorant_prefix_budget positive_majorant_rows)
open LeanProofs.IPRA.Foundations.FiniteQueryDemand (finiteMaximum)

variable {n : ℕ} {Γ : List (Fm PTm n)}

abbrev productMajorant : PTm 2 :=
  productRows TwistSquareBoxScaleEnvelope.majorant TwistReciprocalEnvelope.majorantRows

def productMajorantData (p k N : PTm n) : PTm n :=
  boxData (two*N) zero (majorantData p prefixNumerator one (two*k) k)

def discrepancy (k N : PTm n) : PTm n := finiteMaximum costRows (boxSize N) (pairT k N)
def rowAllowance (k N : PTm n) : PTm n := succ (discrepancy k N)
def errorCost (k N : PTm n) : PTm n := boxSize N*rowAllowance k N
def clock (k N p : PTm n) : PTm n := GaussianFastValueCut.exponent (num 5*(two*N)+errorCost k N) p

abbrev majorantRows : PTm 2 := paddedRows productMajorant
def boxParam (p k N : PTm n) : PTm n := paddedData (productMajorantData p k N) (rowAllowance k N) (unit p)
ipra_subst productMajorantData
ipra_subst discrepancy
ipra_subst rowAllowance
ipra_subst boxParam

private theorem prefix_real : Γ ⊢[PRAAx] ZT.eq
    (ComplexLogarithmRemainder.im (prefixNumerator : PTm n)) (ZT.ofNat zero) := by
  apply ZT.derive
  simp [prefixNumerator, GaussianRootAlgebra.im_scale, GaussianRootAlgebra.im_one, ZT.toZ_ofNat, Q.mk_zero, map_zero]

def surrogateRows : PTm 2 := boxRows (pairBody (productRows scaleRows reciprocalRows))

theorem surrogate_dominated (p k N : PTm n) (hk : Γ ⊢[PRAAx] le two k)
    (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] rows surrogateRows productMajorant (boxSize N)
      (pairT N (pairT N (surrogateParam p k N))) (productMajorantData p k N) := by
  let s := TwistSquareBoxScaleEnvelope.majorant
  let f := TwistReciprocalEnvelope.majorantRows
  let x := majorantData p prefixNumerator one (two*k) k
  let w := pairBody (productRows scaleRows reciprocalRows)
  have sDom := TwistSquareBoxScaleEnvelope.original_rows p k zero hk
  have fDom := factor_dominated p k N hk
  have live := occupied_product_majorant scaleRows reciprocalRows s f N (pairT p k)
    (factorData p k) zero x hN sDom fDom
  have fPos := positive_majorant_rows p (two*N) prefixNumerator one (two*k) k (prefix_source k hk) prefix_real
  exact box_rows_dominated w s f N (pairT N (surrogateParam p k N)) zero x
    hN (TwistSquareBoxScaleEnvelope.positive_rows zero) fPos live

theorem row_error (p k N j : PTm n) (hk : Γ ⊢[PRAAx] le two k) (hN : Γ ⊢[PRAAx] le one N)
    (hj : Γ ⊢[PRAAx] lt j (boxSize N)) :
    Γ ⊢[PRAAx] distanceBounded (inst2 (boxRows pairRows) j (pairT N (pairParam p k N)))
      (inst2 surrogateRows j (pairT N (pairT N (surrogateParam p k N)))) (discrepancy k N) (unit p) := by
  have h := uniform_error p k N (le_trans Common.one_le_two hk) hN
  ipra_cases (lt_or_le (backward N j) (pairSize N)) as [inside, outside] with [h, hj]
  · refine .impE (.impE ?_ hj) inside
    simpa [TwistSquareFactorBoxDiscrepancy.occupiedDistance, surrogateRows, discrepancy] using h.allE j
  · exact distance_congr (box_empty pairRows N (pairParam p k N) j outside).eqSymm
      (box_empty (pairBody (productRows scaleRows reciprocalRows)) N (pairT N (surrogateParam p k N)) j outside).eqSymm
      (.eqRefl _) (.eqRefl _) (distance_radius_mono_same (unit_positive p) (zero_le _)
        (distance_refl_zero qzero _ (unit_positive p)))

theorem row_dominated (p k N j : PTm n) (hk : Γ ⊢[PRAAx] le two k) (hN : Γ ⊢[PRAAx] le one N)
    (hj : Γ ⊢[PRAAx] lt j (boxSize N)) :
    Γ ⊢[PRAAx] dominates (inst2 (boxRows pairRows) j (pairT N (pairParam p k N)))
      (inst2 majorantRows j (boxParam p k N)) := by
  have h := row_at surrogateRows productMajorant (boxSize N) _ _ j (surrogate_dominated p k N hk hN) hj
  have hp := unit_positive (Γ := Γ) p
  have near := distance_radius_mono_same hp (le_succ_self (discrepancy k N)) (row_error p k N j hk hN hj)
  exact dominates_congr (.eqRefl _) (padded_at productMajorant j (productMajorantData p k N)
    (rowAllowance k N) (unit p)).eqSymm (dominated_with_error _ _ _ _ _ hp near h)

theorem positive_rows (p k N : PTm n) (hk : Γ ⊢[PRAAx] le two k) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] positiveTerms majorantRows (boxSize N) (boxParam p k N) := by
  ipra_enter [hj] with [hk, hN] using [subst_boxParam, subst_boxSize]
  have h := row_dominated (Syn.shift p) (Syn.shift k) (Syn.shift N) (var 0) hk hN hj
  exact .andI h.andE₁ h.andE₂.andE₁

theorem positive_majorant_bound (p k N : PTm n) (hk : Γ ⊢[PRAAx] le two k) (hN : Γ ⊢[PRAAx] le one N)
    (hPrefix : Γ ⊢[PRAAx] le (num 5*(two*N)) (unit p)) (hError : Γ ⊢[PRAAx] le (errorCost k N) (unit p)) :
    let A := ((num 8*(two+two*k))*(two+two*k))*(two+two*k)
    Γ ⊢[PRAAx] bounded (sum majorantRows (boxSize N) (boxParam p k N)) (A+one) one := by
  intro A
  let G := two+two*k
  let x := majorantData p prefixNumerator one (two*k) k
  have hp := unit_positive (Γ := Γ) p
  have hB := Common.one_le_two_mul N hN
  have orig := majorant_prefix_budget p (two*N) prefixNumerator one (two*k) k (prefix_source k hk) hB
  have hF : Γ ⊢[PRAAx] bounded (sum TwistReciprocalEnvelope.majorantRows (two*N) x) G one := by
    refine bounded_radius_mono _ _ _ _ _ hp (le_refl one) ?_ orig
    ipra_le! with [hPrefix] using [G]
  have box := box_bound TwistSquareBoxScaleEnvelope.majorant TwistReciprocalEnvelope.majorantRows (two*N) zero x
    (num 8) one G one hB (le_refl _) (le_refl _) (TwistSquareBoxScaleEnvelope.scale_budget zero) hF
  have base : Γ ⊢[PRAAx] bounded (sum productMajorant (boxSize N) (productMajorantData p k N)) A one :=
    GaussianRationalReciprocal.bound_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) box
  exact padded_bound_one productMajorant (boxSize N) (productMajorantData p k N)
    (rowAllowance k N) (unit p) A hp hError base

theorem positive_majorant_bound_at_clock (k N p : PTm n) (hk : Γ ⊢[PRAAx] le two k) (hN : Γ ⊢[PRAAx] le one N) :
    let A := ((num 8*(two+two*k))*(two+two*k))*(two+two*k)
    Γ ⊢[PRAAx] bounded (sum majorantRows (boxSize N) (boxParam (clock k N p) k N)) (A+one) one := by
  intro A
  let J := num 5*(two*N)+errorCost k N
  have h := GaussianFastValueCut.query_budget (Γ := Γ) J p
  have p0 : Γ ⊢[PRAAx] le J (unit (clock k N p)) :=
    le_trans (le_congr (by ipra_ring) (.eqRefl _) (mul_le_mul_left J (unit_positive p))) h
  exact positive_majorant_bound _ k N hk hN (le_trans (le_add_right _ _) p0) (le_trans (le_add_left _ _) p0)

#print axioms positive_rows
#print axioms positive_majorant_bound_at_clock

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistSquareReciprocalMajorant
