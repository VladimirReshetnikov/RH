import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistNonsquareReciprocalSample
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.QSumTactics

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
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono_same norm_from_distance_same)
open GaussianRationalFiniteSum (sum)
open GaussianPositiveRealArithmetic (positiveTerms)
open GaussianRationalAxisMajorant (dominates dominates_congr dominated_with_error pad pad_distance rows sum_bound)
open TwistNonsquareReciprocalBudget (rawProductRows positiveProductRows positiveProductData
  product_row_majorized positive_product_bound)
open TwistNonsquareReciprocalSample (originalRows originalData costRows errorCost clock original_row_error)
open LeanProofs.IPRA.Foundations.FiniteQueryDemand (finiteMaximum finiteMaximum_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def rowBudget (k N : PTm n) : PTm n := finiteMaximum costRows (N*N) (pairT k N)

def majorantRows : PTm 2 :=
  pad (inst2 positiveProductRows (var 0) (fstT (var 1))) (fstT (sndT (var 1))) (sndT (sndT (var 1)))

def majorantData (p k N : PTm n) : PTm n :=
  pairT (positiveProductData p k N) (pairT (rowBudget k N) (unit p))

ipra_subst rowBudget
ipra_subst majorantData

private theorem singleton_vec (x : PTm n) : (fun _ : Fin 1 => x) = ![x] := by
  funext j
  fin_cases j
  rfl

theorem majorant_at (p k N i : PTm n) :
    Γ ⊢[PRAAx] inst2 majorantRows i (majorantData p k N) ≐
      pad (inst2 positiveProductRows i (positiveProductData p k N)) (rowBudget k N) (unit p) := by
  let x := positiveProductData p k N
  let J := rowBudget k N
  let D := unit p
  let args := majorantData p k N
  have right := snd_pair (Γ := Γ) x (pairT J D)
  have read := Prf.eqCongr (Γ := Γ) (Ax := PRAAx) (pad (inst2 positiveProductRows (var 0) (var 1)) (var 2) (var 3) : PTm 4)
    (σ := ![i, fstT args, fstT (sndT args), sndT (sndT args)]) (σ' := ![i,x,J,D])
    (fun j => by
      fin_cases j
      · exact .eqRefl i
      · exact fst_pair x (pairT J D)
      · exact (congrFst right).eqTrans (fst_pair J D)
      · exact (congrSnd right).eqTrans (snd_pair J D))
  simpa [majorantRows, args, majorantData, x, J, D, inst2, Syn.subst_subst, subst_vecCons,
    subst_vecEmpty, singleton_vec] using read

theorem dominated_row (p k N i : PTm n) (hk : Γ ⊢[PRAAx] le one k) (hi : Γ ⊢[PRAAx] lt i (N*N)) :
    Γ ⊢[PRAAx] dominates (inst2 originalRows i (originalData p k N))
      (inst2 majorantRows i (majorantData p k N)) := by
  have hp := unit_positive (Γ := Γ) p
  have h := product_row_majorized p k N i hk
  have near := distance_radius_mono_same hp (finiteMaximum_at costRows (x := pairT k N) hi)
    (original_row_error p k N i hk)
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

private theorem sum_distance (p k N : PTm n) :
    Γ ⊢[PRAAx] distanceBounded (sum majorantRows (N*N) (majorantData p k N))
      (sum positiveProductRows (N*N) (positiveProductData p k N)) (errorCost k N) (unit p) := by
  let J := rowBudget k N
  change Γ ⊢[PRAAx] distanceBounded _ _ ((N*N)*J) (unit p)
  ipra_qsum_dist J (unit p) [_hi] using [J, subst_majorantData, TwistNonsquareReciprocalBudget.subst_positiveProductData]
  let P := Syn.shift p
  let K := Syn.shift k
  let M := Syn.shift N
  let i : PTm (n+1) := var 0
  have read := majorant_at (Γ := lt i (M*M) :: Γ.map Fm.shift) P K M i
  exact distance_congr read.eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _)
    (pad_distance _ _ _ (unit_positive P))

theorem positive_majorant_bound (p k N : PTm n) (hk : Γ ⊢[PRAAx] le one k) (hN : Γ ⊢[PRAAx] le one N)
    (hPrefix : Γ ⊢[PRAAx] le (num 5*N) (unit p)) (hError : Γ ⊢[PRAAx] le (errorCost k N) (unit p)) :
    let A := (two*(one+two*k))*(two*(one+two*k))
    Γ ⊢[PRAAx] bounded (sum majorantRows (N*N) (majorantData p k N)) (A+one) one := by
  intro A
  let J := errorCost k N
  let D := unit p
  have hp : Γ ⊢[PRAAx] le one D := unit_positive p
  have base : Γ ⊢[PRAAx] bounded (sum positiveProductRows (N*N) (positiveProductData p k N)) A one :=
    positive_product_bound p k N hk hN hPrefix
  have pay : Γ ⊢[PRAAx] bounded (sum positiveProductRows (N*N) (positiveProductData p k N)) (A*D) D :=
    bounded_radius_mono _ _ _ _ _ (le_refl one) hp
      (le_congr (.eqRefl _) (Common.mul_one_right (A*D)).eqSymm (le_refl _)) base
  refine bounded_radius_mono _ _ _ _ _ hp (le_refl one) ?_ (norm_from_distance_same hp (sum_distance p k N) pay)
  change Γ ⊢[PRAAx] le ((J+A*D)*one) ((A+one)*D)
  exact le_congr (by ipra_ring) (by ipra_ring)
    (add_le_add_right (A*D) (show Γ ⊢[PRAAx] le J D from hError))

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
