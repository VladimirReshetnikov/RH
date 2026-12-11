import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistNonsquareReciprocalSample
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.WeightedSums.GaussianRationalPositivePadding

/-!
# Positive finite majorant with the original reciprocal sampling surplus

A uniform nonnegative radius pays the named-product discrepancy in
each row. The finite sum of the positive majorants pays this surplus
once for each address in the original rectangle.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistNonsquareReciprocalMajorant

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalDistanceOrder (distance_radius_mono_same)
open GaussianRationalFiniteSum (sum)
open GaussianPositiveRealArithmetic (positiveTerms)
open GaussianRationalAxisMajorant (dominates dominates_congr dominated_with_error pad rows sum_bound)
open GaussianRationalPositivePadding (paddedRows paddedData padded_at padded_bound_one)
open TwistNonsquareReciprocalBudget (rawProductRows rawProductData positiveProductRows positiveProductData
  product_row_majorized positive_product_bound)
open TwistNonsquareReciprocalSample (originalRows originalData costRows discrepancy rowAllowance errorCost clock original_row_error)
open LeanProofs.IPRA.Foundations.FiniteQueryDemand (finiteMaximum_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

abbrev majorantRows : PTm 2 := paddedRows positiveProductRows

def majorantData (p k N : PTm n) : PTm n :=
  paddedData (positiveProductData p k N) (rowAllowance k N) (unit p)
ipra_subst majorantData

theorem majorant_at (p k N i : PTm n) :
    Γ ⊢[PRAAx] inst2 majorantRows i (majorantData p k N) ≐
      pad (inst2 positiveProductRows i (positiveProductData p k N)) (rowAllowance k N) (unit p) :=
  padded_at positiveProductRows i (positiveProductData p k N) (rowAllowance k N) (unit p)

theorem uniform_row_error (p k N i : PTm n) (hk : Γ ⊢[PRAAx] le one k) (hi : Γ ⊢[PRAAx] lt i (N*N)) :
    Γ ⊢[PRAAx] distanceBounded (inst2 originalRows i (originalData p k N))
      (inst2 rawProductRows i (rawProductData p k N)) (discrepancy k N) (unit p) :=
  distance_radius_mono_same (unit_positive p) (finiteMaximum_at costRows (x := pairT k N) hi)
    (original_row_error p k N i hk)

theorem dominated_row (p k N i : PTm n) (hk : Γ ⊢[PRAAx] le one k) (hi : Γ ⊢[PRAAx] lt i (N*N)) :
    Γ ⊢[PRAAx] dominates (inst2 originalRows i (originalData p k N))
      (inst2 majorantRows i (majorantData p k N)) := by
  have hp := unit_positive (Γ := Γ) p
  have h := product_row_majorized p k N i hk
  have near := distance_radius_mono_same hp (le_add_right (discrepancy k N) (num 3))
    (uniform_row_error p k N i hk hi)
  exact dominates_congr (.eqRefl _) (majorant_at p k N i).eqSymm (dominated_with_error _ _ _ _ _ hp near h)

theorem terms_dominated (p k N : PTm n) (hk : Γ ⊢[PRAAx] le one k) :
    Γ ⊢[PRAAx] rows originalRows majorantRows (N*N) (originalData p k N) (majorantData p k N) := by
  ipra_enter [hi] with [hk] using [subst_majorantData, TwistNonsquareReciprocalSample.subst_originalData]
  exact dominated_row (Syn.shift p) (Syn.shift k) (Syn.shift N) (var 0) hk hi

theorem positive_rows (p k N : PTm n) (hk : Γ ⊢[PRAAx] le one k) :
    Γ ⊢[PRAAx] positiveTerms majorantRows (N*N) (majorantData p k N) := by
  ipra_enter [hi] with [hk] using [subst_majorantData]
  have h := dominated_row (Syn.shift p) (Syn.shift k) (Syn.shift N) (var 0) hk hi
  exact .andI h.andE₁ h.andE₂.andE₁

theorem positive_majorant_bound (p k N : PTm n) (hk : Γ ⊢[PRAAx] le one k) (hN : Γ ⊢[PRAAx] le one N)
    (hPrefix : Γ ⊢[PRAAx] le (num 5*N) (unit p)) (hError : Γ ⊢[PRAAx] le (errorCost k N) (unit p)) :
    let A := (two*(one+two*k))*(two*(one+two*k))
    Γ ⊢[PRAAx] bounded (sum majorantRows (N*N) (majorantData p k N)) (A+one) one := by
  intro A
  exact padded_bound_one positiveProductRows (N*N) (positiveProductData p k N) (rowAllowance k N) (unit p)
    A (unit_positive p) hError (positive_product_bound p k N hk hN hPrefix)

/-- The computed clock pays the positive surplus over the full box. -/
theorem positive_majorant_bound_at_clock (k N p : PTm n) (hk : Γ ⊢[PRAAx] le one k) (hN : Γ ⊢[PRAAx] le one N) :
    let A := (two*(one+two*k))*(two*(one+two*k))
    Γ ⊢[PRAAx] bounded (sum majorantRows (N*N) (majorantData (clock k N p) k N)) (A+one) one := by
  intro A
  let J := num 5*N+errorCost k N
  have h := GaussianFastValueCut.query_budget (Γ := Γ) J p
  have p0 : Γ ⊢[PRAAx] le J (unit (clock k N p)) :=
    le_trans (le_congr (by ipra_ring) (.eqRefl _) (mul_le_mul_left J (unit_positive p))) h
  exact positive_majorant_bound _ k N hk hN (le_trans (le_add_right _ _) p0) (le_trans (le_add_left _ _) p0)

theorem original_sum_bound_at_clock (k N p : PTm n) (hk : Γ ⊢[PRAAx] le one k) (hN : Γ ⊢[PRAAx] le one N) :
    let A := (two*(one+two*k))*(two*(one+two*k))
    Γ ⊢[PRAAx] bounded (sum originalRows (N*N) (originalData (clock k N p) k N)) (A+one) one :=
  sum_bound _ _ _ _ _ _ _ (le_refl one) (terms_dominated (clock k N p) k N hk)
    (positive_majorant_bound_at_clock k N p hk hN)

#print axioms terms_dominated
#print axioms original_sum_bound_at_clock

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistNonsquareReciprocalMajorant
