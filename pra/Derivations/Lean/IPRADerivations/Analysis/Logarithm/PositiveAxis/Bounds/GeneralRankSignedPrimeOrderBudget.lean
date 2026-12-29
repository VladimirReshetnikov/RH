import IPRADerivations.Analysis.Exponential.FiniteSeries.Graded.GeneralRankHalfThresholdComparison
import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.SignedPrimeCeilingAndMultiModulusBounds
import IPRADerivations.Core.WeightedDeltaSum
import IPRADerivations.Core.WeightedRowSums

/-! # General-rank `(r, v)` signed prime-order budgets and delta-level discount splitting

Combines `GeneralRankHalfThresholdComparison`, `SignedPrimeCeilingAndMultiModulusBounds`,
`WeightedDeltaSum`, and `WeightedRowSums` to provide a domain-independent, arbitrary-`(r, v)`
signed prime-order budget pipeline:
1. Arity-2 allowance and discount rows (`allowanceRowGeneral`, `discountRowGeneral`) with
   exact evaluation lemmas (`allowanceRowGeneral_at`, `discountRowGeneral_at`).
2. Per-prime index elimination bridge (`order_row_bound_of_index_general`).
3. Summed signed prime-order budget (`orderTotalGeneral`, `order_total_bound_general`) and
   end-to-end `RationalLogarithmRate.under` theorem (`under_prescribed_of_general_order_rows`).
4. Prime-weight and delta-level decompositions (`placeAllowanceGeneral`,
   `place_allowance_general_eq`, `sourceDiscountGeneral`, `discount_sum_general`,
   `lower_discount_general`).
5. Endpoint reservation (`k * r` copies of the loss) and net order budget
   (`endpointRowGeneral`, `endpointsPaidGeneral`, `endpoint_sum_general`,
   `retainedDiscountGeneral`, `netOrderBudgetGeneral`, `order_total_le_net_general`,
   `netOrderBudget_le_of_retained_lower`).
6. Specializations to the five-term `multiChargeValBody` (`sourceDiscount_multiCharge_column_eq`,
   `retainedDiscount_multiCharge_column_eq`, `sourceDiscount_multiCharge_column_le`).

Placed strictly outside `GRH/` with zero `GRH/` direct or transitive imports. -/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.Analysis.GeneralRankSignedPrimeOrderBudget

open_ipra
open LeanProofs.IPRA.Analysis.GradedExponential
  (comparison_of_index_general rowAllowanceGeneral rowDiscountGeneral)
open LeanProofs.IPRA.Analysis.HarmonicWeightedValuationBounds (harmonicValSum)
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.Analysis.RationalLogarithmRate
  (harmonicUpper primeLowerWeight primeSignedPrices primeWeight prime_lower_split
   prime_upper_split signed_prime_budget under)
open LeanProofs.IPRA.Analysis.SignedPrimeCeilingAndMultiModulusBounds
  (column_multiCharge_sum_eq column_multiCharge_sum_le multiChargeValBody
   under_prescribed_of_row_bounds)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainWeight (column mask)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.WeightedFubini (weighted_delta weighted_linear)

variable {Γ : List (Fm PTm 1)}

-- ============================================================================
-- Section 1: General-rank arity-2 allowance and discount rows
-- ============================================================================

def allowanceRowGeneral (D_scale r P k L_lift : PTm 1)
    (principalBody selectionBody : PTm 2) : PTm 2 :=
  Syn.shift D_scale *
    (Syn.shift (k * r * L_lift) * principalBody +
     Syn.shift (two * P * r * L_lift + num 3) * selectionBody)

def discountRowGeneral (D_scale r v P k R t_steps ell a_level : PTm 1)
    (chargeRow lossBody : PTm 2) : PTm 2 :=
  Syn.shift D_scale *
    (Syn.shift (v * R) * chargeRow +
     Syn.shift (P * r) * (eqb (var 0) (Syn.shift ell) * Syn.shift a_level)) +
    Syn.shift (k * (r + num 18 * t_steps)) * lossBody

theorem allowanceRowGeneral_at (D_scale r P k L_lift p : PTm 1)
    (principalBody selectionBody : PTm 2) :
    inst2 (allowanceRowGeneral D_scale r P k L_lift principalBody selectionBody) p (var 0) =
      D_scale * (k * r * L_lift * inst2 principalBody p (var 0) +
        (two * P * r * L_lift + num 3) * inst2 selectionBody p (var 0)) := by
  simp only [inst2, allowanceRowGeneral, PTm.subst_mul, PTm.subst_add, subst_shift_unary]

theorem discountRowGeneral_at (D_scale r v P k R t_steps ell a_level p : PTm 1)
    (chargeRow lossBody : PTm 2) :
    inst2 (discountRowGeneral D_scale r v P k R t_steps ell a_level chargeRow lossBody) p (var 0) =
      D_scale * (v * R * inst2 chargeRow p (var 0) + P * r * (eqb p ell * a_level)) +
        k * (r + num 18 * t_steps) * inst2 lossBody p (var 0) := by
  simp only [inst2, discountRowGeneral, PTm.subst_mul, PTm.subst_add, subst_eqb,
    Syn.subst_var, Matrix.cons_val_zero, subst_shift_unary]

-- ============================================================================
-- Section 2: Per-prime bridge from `comparison_of_index_general`
-- ============================================================================

theorem order_row_bound_of_index_general
    {o : ZT 1} {H_den r v P k L_lift R t_steps ell a_level i p : PTm 1}
    {principalBody selectionBody chargeRow lossBody : PTm 2}
    (index : Γ ⊢[PRAAx] le (num 9 * k * t_steps * inst2 lossBody p (var 0))
      (two * H_den * (i + inst2 selectionBody p (var 0))))
    (bound : Γ ⊢[PRAAx] zle
      (ZT.ofNat (two * H_den) * o +
       ZT.ofNat (rowDiscountGeneral r v H_den P k (inst2 lossBody p (var 0)) i R
         (inst2 chargeRow p (var 0)) (eqb p ell * a_level)))
      (ZT.ofNat (rowAllowanceGeneral r H_den P k L_lift
         (inst2 principalBody p (var 0)) (inst2 selectionBody p (var 0))))) :
    Γ ⊢[PRAAx] zle
      (ZT.ofNat (two * H_den) * o +
       ZT.ofNat (inst2 (discountRowGeneral (two * H_den) r v P k R t_steps ell a_level
         chargeRow lossBody) p (var 0)))
      (ZT.ofNat (inst2 (allowanceRowGeneral (two * H_den) r P k L_lift
         principalBody selectionBody) p (var 0))) := by
  rw [discountRowGeneral_at, allowanceRowGeneral_at]
  exact comparison_of_index_general index bound

-- ============================================================================
-- Section 3: Total prime-sum order budget and `under` in `PRAModel`
-- ============================================================================

def orderTotalGeneral (D_scale r v P k L_lift R t_steps ell a_level : PTm 1)
    (principalBody selectionBody chargeRow lossBody : PTm 2) (B L N : PTm 1) : ZT 1 :=
  ⟨ap2 (sumF (allowanceRowGeneral D_scale r P k L_lift principalBody selectionBody *
      primeWeight B L)) N (var 0),
   ap2 (sumF (discountRowGeneral D_scale r v P k R t_steps ell a_level chargeRow lossBody *
      primeLowerWeight B L)) N (var 0)⟩

theorem order_total_bound_general {M : PRAModel} {x : M.V}
    (f : ZT 2) (D_scale r v P k L_lift R t_steps ell a_level : PTm 1)
    (principalBody selectionBody chargeRow lossBody : PTm 2) (B L N : PTm 1)
    (hrows : ∀ p : PTm 1, lt p N ∈ theory M x →
      (prime p ⟶ zle (ZT.ofNat D_scale * f.subst ![p, var 0] +
          ZT.ofNat (inst2 (discountRowGeneral D_scale r v P k R t_steps ell a_level
            chargeRow lossBody) p (var 0)))
        (ZT.ofNat (inst2 (allowanceRowGeneral D_scale r P k L_lift
          principalBody selectionBody) p (var 0)))) ∈ theory M x) :
    zle (ZT.ofNat D_scale * (primeSignedPrices f B L).sum N (var 0))
      (orderTotalGeneral D_scale r v P k L_lift R t_steps ell a_level
        principalBody selectionBody chargeRow lossBody B L N) ∈ theory M x := by
  have h := signed_prime_budget (M := M) (x := x) f
    (allowanceRowGeneral D_scale r P k L_lift principalBody selectionBody)
    (discountRowGeneral D_scale r v P k R t_steps ell a_level chargeRow lossBody)
    B L D_scale N hrows
  ipra_derive [h]
  ipra_zle [orderTotalGeneral] zsl h

theorem under_prescribed_of_general_order_rows {M : PRAModel} {x : M.V}
    (f : ZT 2) (D_scale r v P k L_lift R t_steps ell a_level : PTm 1)
    (principalBody selectionBody chargeRow lossBody : PTm 2) (B L N : PTm 1)
    (hD : le one D_scale ∈ theory M x)
    (hB : le one B ∈ theory M x)
    (hL : le (B * N) L ∈ theory M x)
    (hrows : ∀ p : PTm 1, lt p N ∈ theory M x →
      (prime p ⟶ zle (ZT.ofNat D_scale * f.subst ![p, var 0] +
          ZT.ofNat (inst2 (discountRowGeneral D_scale r v P k R t_steps ell a_level
            chargeRow lossBody) p (var 0)))
        (ZT.ofNat (inst2 (allowanceRowGeneral D_scale r P k L_lift
          principalBody selectionBody) p (var 0)))) ∈ theory M x) :
    let a := allowanceRowGeneral D_scale r P k L_lift principalBody selectionBody
    let b := discountRowGeneral D_scale r v P k R t_steps ell a_level chargeRow lossBody
    let X := RationalPrimeValuation.prescribed f (var 0) N
    under (IntOrder.zabs (RationalSupMetric.numeratorOf X))
      (RationalSupMetric.denominatorOf X) (D_scale * (B * fact L))
      ⟨B * ap2 (sumF (a * column B L)) N (var 0) + fact L * ap2 (sumF (a * mask)) N (var 0),
       B * ap2 (sumF (b * column B L)) N (var 0)⟩ ∈ theory M x :=
  under_prescribed_of_row_bounds f
    (allowanceRowGeneral D_scale r P k L_lift principalBody selectionBody)
    (discountRowGeneral D_scale r v P k R t_steps ell a_level chargeRow lossBody)
    B L D_scale N hD hB hL hrows

-- ============================================================================
-- Section 4: Prime-weight and delta-level decompositions
-- ============================================================================

def placeAllowanceGeneral (D_scale r P k L_lift : PTm 1)
    (principalBody selectionBody : PTm 2) (B L N : PTm 1) : PTm 1 :=
  D_scale *
    (k * r * L_lift *
      (B * ap2 (sumF (principalBody * column B L)) N (var 0) +
       fact L * ap2 (sumF (principalBody * mask)) N (var 0)) +
     (two * P * r * L_lift + num 3) * ap2 (sumF (selectionBody * primeWeight B L)) N (var 0))

theorem place_allowance_general_eq (D_scale r P k L_lift : PTm 1)
    (principalBody selectionBody : PTm 2) (B L N : PTm 1) :
    Γ ⊢[PRAAx] ap2 (sumF (allowanceRowGeneral D_scale r P k L_lift principalBody selectionBody *
        primeWeight B L)) N (var 0) ≐
      placeAllowanceGeneral D_scale r P k L_lift principalBody selectionBody B L N := by
  have split := prime_upper_split (Γ := Γ) principalBody B L N
  refine (weighted_linear principalBody selectionBody (primeWeight B L)
    D_scale (k * r * L_lift) (two * P * r * L_lift + num 3) N).eqTrans ?_
  exact congrMul (.eqRefl D_scale) (congrAdd (congrMul (.eqRefl _) split) (.eqRefl _))

def sourceDiscountGeneral (D_scale r v P k R t_steps ell a_level : PTm 1)
    (chargeRow lossBody w : PTm 2) (N : PTm 1) : PTm 1 :=
  D_scale * (v * R * ap2 (sumF (chargeRow * w)) N (var 0) +
      P * r * (a_level * inst2 w ell (var 0))) +
    k * (r + num 18 * t_steps) * ap2 (sumF (lossBody * w)) N (var 0)

theorem discount_sum_general (D_scale r v P k R t_steps ell a_level : PTm 1)
    (chargeRow lossBody w : PTm 2) (N : PTm 1)
    (hell : Γ ⊢[PRAAx] lt ell N) :
    Γ ⊢[PRAAx] ap2 (sumF (discountRowGeneral D_scale r v P k R t_steps ell a_level
        chargeRow lossBody * w)) N (var 0) ≐
      sourceDiscountGeneral D_scale r v P k R t_steps ell a_level chargeRow lossBody w N := by
  let R_coeff := v * R
  let P_coeff := P * r
  let K_coeff := k * (r + num 18 * t_steps)
  have delta := weighted_delta w a_level hell
  refine Prf.eqTrans ?_ (congrAdd (congrMul (.eqRefl D_scale)
    (congrAdd (.eqRefl (R_coeff * ap2 (sumF (chargeRow * w)) N (var 0)))
      (congrMul (.eqRefl P_coeff) delta)))
    (.eqRefl (K_coeff * ap2 (sumF (lossBody * w)) N (var 0))))
  ipra_sum_lin on N [_hi]
  simp only [inst2_vars, discountRowGeneral, R_coeff, P_coeff, K_coeff, Syn.shift]
  ipra_ring

theorem lower_discount_general (D_scale r v P k R t_steps ell a_level : PTm 1)
    (chargeRow lossBody : PTm 2) (B L N : PTm 1)
    (hell : Γ ⊢[PRAAx] lt ell N) :
    Γ ⊢[PRAAx] ap2 (sumF (discountRowGeneral D_scale r v P k R t_steps ell a_level
        chargeRow lossBody * primeLowerWeight B L)) N (var 0) ≐
      B * sourceDiscountGeneral D_scale r v P k R t_steps ell a_level
        chargeRow lossBody (column B L) N :=
  (prime_lower_split _ B L N).eqTrans
    (congrMul (.eqRefl B) (discount_sum_general D_scale r v P k R t_steps ell a_level
      chargeRow lossBody (column B L) N hell))

-- ============================================================================
-- Section 5: Endpoint reservation and net order budget
-- ============================================================================

def endpointRowGeneral (r P k L_lift : PTm 1)
    (principalBody selectionBody : PTm 2) (B L : PTm 1) : PTm 2 :=
  Syn.shift (k * r * L_lift * fact L) * (principalBody * mask) +
    Syn.shift (two * P * r * L_lift + num 3) * (selectionBody * primeWeight B L)

def endpointsPaidGeneral (D_scale r P k L_lift : PTm 1)
    (principalBody selectionBody lossBody : PTm 2) (B L N : PTm 1) : Fm PTm 1 :=
  le (D_scale * ap2 (sumF (endpointRowGeneral r P k L_lift principalBody selectionBody B L))
        N (var 0))
     (B * k * r * ap2 (sumF (lossBody * column B L)) N (var 0))

theorem endpoint_sum_general (r P k L_lift : PTm 1)
    (principalBody selectionBody : PTm 2) (B L N : PTm 1) :
    Γ ⊢[PRAAx] ap2 (sumF (endpointRowGeneral r P k L_lift principalBody selectionBody B L))
        N (var 0) ≐
      k * r * L_lift * fact L * ap2 (sumF (principalBody * mask)) N (var 0) +
      (two * P * r * L_lift + num 3) * ap2 (sumF (selectionBody * primeWeight B L)) N (var 0) := by
  let U_coeff := k * r * L_lift * fact L
  let V_coeff := two * P * r * L_lift + num 3
  change Γ ⊢[PRAAx]
    ap2 (sumF (Syn.shift U_coeff * (principalBody * mask) +
      Syn.shift V_coeff * (selectionBody * primeWeight B L))) N (var 0) ≐
    U_coeff * ap2 (sumF (principalBody * mask)) N (var 0) +
    V_coeff * ap2 (sumF (selectionBody * primeWeight B L)) N (var 0)
  ipra_sum_lin on N [_hi]
  simp only [inst2_vars]
  ipra_ring

def retainedDiscountGeneral (D_scale r v P k R t_steps ell a_level : PTm 1)
    (chargeRow lossBody w : PTm 2) (N : PTm 1) : PTm 1 :=
  D_scale * (v * R * ap2 (sumF (chargeRow * w)) N (var 0) +
      P * r * (a_level * inst2 w ell (var 0))) +
    k * (num 18 * t_steps) * ap2 (sumF (lossBody * w)) N (var 0)

def netOrderBudgetGeneral (D_scale r v P k L_lift R t_steps ell a_level : PTm 1)
    (principalBody chargeRow lossBody : PTm 2) (B L N : PTm 1) : ZT 1 :=
  ⟨D_scale * (k * r * L_lift * ap2 (sumF (principalBody * column B L)) N (var 0)),
   retainedDiscountGeneral D_scale r v P k R t_steps ell a_level
     chargeRow lossBody (column B L) N⟩

theorem order_total_le_net_general (D_scale r v P k L_lift R t_steps ell a_level : PTm 1)
    (principalBody selectionBody chargeRow lossBody : PTm 2) (B L N : PTm 1)
    (hell : Γ ⊢[PRAAx] lt ell N)
    (paid : Γ ⊢[PRAAx] endpointsPaidGeneral D_scale r P k L_lift
      principalBody selectionBody lossBody B L N) :
    Γ ⊢[PRAAx] zle
      (orderTotalGeneral D_scale r v P k L_lift R t_steps ell a_level
        principalBody selectionBody chargeRow lossBody B L N)
      (ZT.ofNat B * netOrderBudgetGeneral D_scale r v P k L_lift R t_steps ell a_level
        principalBody chargeRow lossBody B L N) := by
  have pos := place_allowance_general_eq (Γ := Γ) D_scale r P k L_lift
    principalBody selectionBody B L N
  have neg := lower_discount_general (Γ := Γ) D_scale r v P k R t_steps ell a_level
    chargeRow lossBody B L N hell
  have eq := endpoint_sum_general (Γ := Γ) r P k L_lift principalBody selectionBody B L N
  unfold endpointsPaidGeneral at paid
  dsimp only [placeAllowanceGeneral] at pos
  dsimp only [sourceDiscountGeneral] at neg
  ipra_zle [orderTotalGeneral, netOrderBudgetGeneral, retainedDiscountGeneral] sl paid
    with natEq neg - natEq pos + 𝔞 D_scale * natEq eq

theorem netOrderBudget_le_of_retained_lower (D_scale r v P k L_lift R t_steps ell a_level : PTm 1)
    (principalBody chargeRow lossBody : PTm 2) (B L N discountLower : PTm 1)
    (hlo : Γ ⊢[PRAAx] le discountLower
      (retainedDiscountGeneral D_scale r v P k R t_steps ell a_level
        chargeRow lossBody (column B L) N)) :
    Γ ⊢[PRAAx] zle
      (netOrderBudgetGeneral D_scale r v P k L_lift R t_steps ell a_level
        principalBody chargeRow lossBody B L N)
      ⟨D_scale * (k * r * L_lift * ap2 (sumF (principalBody * column B L)) N (var 0)),
       discountLower⟩ := by
  ipra_zle [netOrderBudgetGeneral] sl hlo

-- ============================================================================
-- Section 6: Specializations to five-term `multiChargeValBody`
-- ============================================================================

theorem sourceDiscount_multiCharge_column_eq
    {D_scale r v P k R t_steps ell a_level c₀ c₁ c₂ c₃ c₄ D_def H U G B L N : PTm 1}
    {lossBody : PTm 2}
    (hH : Γ ⊢[PRAAx] le one H) (hG : Γ ⊢[PRAAx] le one G) :
    Γ ⊢[PRAAx] sourceDiscountGeneral D_scale r v P k R t_steps ell a_level
        (multiChargeValBody c₀ c₁ c₂ c₃ c₄ D_def H U G) lossBody (column B L) N ≐
      D_scale * (v * R *
          (c₀ * harmonicValSum B (fact L) N D_def +
           (c₁ + c₄) * harmonicValSum B (fact L) N H +
           c₂ * harmonicValSum B (fact L) N U +
           (c₃ + c₄) * harmonicValSum B (fact L) N G) +
        P * r * (a_level * inst2 (column B L) ell (var 0))) +
      k * (r + num 18 * t_steps) * ap2 (sumF (lossBody * column B L)) N (var 0) :=
  congrAdd (congrMul (.eqRefl D_scale)
    (congrAdd (congrMul (.eqRefl (v * R)) (column_multiCharge_sum_eq hH hG)) (.eqRefl _)))
    (.eqRefl _)

theorem retainedDiscount_multiCharge_column_eq
    {D_scale r v P k R t_steps ell a_level c₀ c₁ c₂ c₃ c₄ D_def H U G B L N : PTm 1}
    {lossBody : PTm 2}
    (hH : Γ ⊢[PRAAx] le one H) (hG : Γ ⊢[PRAAx] le one G) :
    Γ ⊢[PRAAx] retainedDiscountGeneral D_scale r v P k R t_steps ell a_level
        (multiChargeValBody c₀ c₁ c₂ c₃ c₄ D_def H U G) lossBody (column B L) N ≐
      D_scale * (v * R *
          (c₀ * harmonicValSum B (fact L) N D_def +
           (c₁ + c₄) * harmonicValSum B (fact L) N H +
           c₂ * harmonicValSum B (fact L) N U +
           (c₃ + c₄) * harmonicValSum B (fact L) N G) +
        P * r * (a_level * inst2 (column B L) ell (var 0))) +
      k * (num 18 * t_steps) * ap2 (sumF (lossBody * column B L)) N (var 0) :=
  congrAdd (congrMul (.eqRefl D_scale)
    (congrAdd (congrMul (.eqRefl (v * R)) (column_multiCharge_sum_eq hH hG)) (.eqRefl _)))
    (.eqRefl _)

theorem sourceDiscount_multiCharge_column_le
    {D_scale r v P k R t_steps ell a_level c₀ c₁ c₂ c₃ c₄ D_def H U G B L N K₀ K₁ K₂ K₃ : PTm 1}
    {lossBody : PTm 2}
    (hD1 : Γ ⊢[PRAAx] le one D_def) (hDb : Γ ⊢[PRAAx] le D_def (pw two K₀))
    (hH1 : Γ ⊢[PRAAx] le one H) (hHb : Γ ⊢[PRAAx] le H (pw two K₁))
    (hU1 : Γ ⊢[PRAAx] le one U) (hUb : Γ ⊢[PRAAx] le U (pw two K₂))
    (hG1 : Γ ⊢[PRAAx] le one G) (hGb : Γ ⊢[PRAAx] le G (pw two K₃))
    (hB : Γ ⊢[PRAAx] le one B) (hL : Γ ⊢[PRAAx] le (B * N) L)
    (h3 : Γ ⊢[PRAAx] le (B * num 3) L) :
    Γ ⊢[PRAAx]
      le (B * sourceDiscountGeneral D_scale r v P k R t_steps ell a_level
            (multiChargeValBody c₀ c₁ c₂ c₃ c₄ D_def H U G) lossBody (column B L) N)
        (D_scale * (v * R *
            ((c₀ * K₀ + (c₁ + c₄) * K₁ + c₂ * K₂ + (c₃ + c₄) * K₃) * harmonicUpper two B L) +
            B * (P * r * (a_level * inst2 (column B L) ell (var 0)))) +
          B * (k * (r + num 18 * t_steps) * ap2 (sumF (lossBody * column B L)) N (var 0))) := by
  have hcol := column_multiCharge_sum_le (c₀ := c₀) (c₁ := c₁) (c₂ := c₂) (c₃ := c₃) (c₄ := c₄)
    hD1 hDb hH1 hHb hU1 hUb hG1 hGb hB hL h3
  have hscaled := mul_le_mul_left (D_scale * (v * R)) hcol
  ipra_le [sourceDiscountGeneral] sl hscaled

#print axioms allowanceRowGeneral_at
#print axioms discountRowGeneral_at
#print axioms order_row_bound_of_index_general
#print axioms order_total_bound_general
#print axioms under_prescribed_of_general_order_rows
#print axioms place_allowance_general_eq
#print axioms discount_sum_general
#print axioms lower_discount_general
#print axioms endpoint_sum_general
#print axioms order_total_le_net_general
#print axioms netOrderBudget_le_of_retained_lower
#print axioms sourceDiscount_multiCharge_column_eq
#print axioms retainedDiscount_multiCharge_column_eq
#print axioms sourceDiscount_multiCharge_column_le

end LeanProofs.IPRA.Analysis.GeneralRankSignedPrimeOrderBudget
