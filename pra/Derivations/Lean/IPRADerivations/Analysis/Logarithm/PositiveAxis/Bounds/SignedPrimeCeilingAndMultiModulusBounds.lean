import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.HarmonicWeightedValuationBounds
import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalPrimeWeightSplit
import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalPrescribedRate
import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalSignedPrimeRate
import IPRADerivations.Foundations.GeneratedModels.Derivations
import IPRADerivations.Foundations.SignedCeilingRowBounds

/-! # Prime-weight valuation sums, multi-charge sums, and signed prime-ceiling `under` bounds

Connects `HarmonicWeightedValuationBounds`, `RationalPrimeWeightSplit`, `RationalPrescribedRate`,
`RationalSignedPrimeRate`, and `SignedCeilingRowBounds` to prove:
1. Binary-ceiling bound on `valSum` (`valSum_le_of_le_two_pow`) and prime-masked valuation laws
   (`isP_mul_val_pw_self`, `isP_mul_val_mul_pos`).
2. Arity-1 prime-weight and mask valuation-sum bridges and bounds:
   - `mask_val_sum_eq`,
   - `primeLowerWeight_val_sum_eq`, `primeLowerWeight_val_sum_le_of_le_two_pow`,
   - `primeWeight_val_sum_eq`, `primeWeight_val_sum_le_of_le_two_pow`,
   - `primeWeight_val_sum_absorbed_le_of_le_two_pow`.
3. Five-term multi-modulus valuation body `multiChargeValBody` (with `H * G` collapse under
   `1 ≤ H`, `1 ≤ G`):
   - `multiChargeValBody_at`, `isP_mul_multiChargeValBody_collapse`,
   - `column_multiCharge_sum_eq`, `primeLowerWeight_multiCharge_sum_eq`,
     `mask_multiCharge_sum_eq`, `primeWeight_multiCharge_sum_eq`,
   - `column_multiCharge_sum_le`, `primeLowerWeight_multiCharge_sum_le`,
     `primeWeight_multiCharge_sum_le`.
4. End-to-end signed prime-ceiling `RationalLogarithmRate.under` theorem in any `PRAModel`:
   - `under_prescribed_of_row_bounds`.

Placed strictly outside `GRH/` with zero `GRH/` direct or transitive imports. -/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.Analysis.SignedPrimeCeilingAndMultiModulusBounds

open_ipra
open LeanProofs.IPRA.Analysis.HarmonicWeightedValuationBounds
  (column_val_sum_eq endpoint_valSum_le_harmonicValSum harmonicValSum
   harmonicValSum_le_of_le_two_pow valSum)
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.Analysis.RationalLogarithmRate
  (harmonicUpper primeLowerWeight primeSignedPrices primeWeight prime_lower_split
   prime_upper_split signed_prime_budget under under_scaled under_signed_prescribed)
open LeanProofs.IPRA.AnalyticNumberTheory.FactorVector (subst_isP subst_val)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainWeight (column mask)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (isP isP_01 prime_of_isP val)
open LeanProofs.IPRA.AnalyticNumberTheory.ValuationMul (val_mul val_pw)
open LeanProofs.IPRA.AnalyticNumberTheory.WeightedValuationSums
  (exponentBody exponentBody_at two_pow_sum_val_le)
open LeanProofs.IPRA.Foundations.ExponentOrder (exponent_le_of_unit_le)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)

variable {n : ℕ} {Γ : List (Fm PTm n)} {Δ : List (Fm PTm 1)}

-- ============================================================================
-- Section 1: Binary-ceiling bound on `valSum` and prime-masked valuation laws
-- ============================================================================

theorem valSum_le_of_le_two_pow {N m K : PTm n}
    (hm : Γ ⊢[PRAAx] le one m) (hub : Γ ⊢[PRAAx] le m (pw two K)) :
    Γ ⊢[PRAAx] le (valSum N m) K :=
  exponent_le_of_unit_le (le_trans (two_pow_sum_val_le hm) hub)

theorem isP_mul_val_pw_self (p k : PTm n) :
    Γ ⊢[PRAAx] isP p * val p (pw p k) ≐ isP p * k := by
  ipra_cases isP_01 p as [hz, ho] with []
  · exact (mul_eq_zero_of_left hz).eqTrans (mul_eq_zero_of_left hz).eqSymm
  · exact congrMul (.eqRefl (isP p)) (val_pw k (prime_of_isP ho).andE₁)

theorem isP_mul_val_mul_pos {p H G : PTm n}
    (hH : Γ ⊢[PRAAx] le one H) (hG : Γ ⊢[PRAAx] le one G) :
    Γ ⊢[PRAAx] isP p * val p (H * G) ≐ isP p * (val p H + val p G) := by
  ipra_cases isP_01 p as [hz, ho] with [hH, hG]
  · exact (mul_eq_zero_of_left hz).eqTrans (mul_eq_zero_of_left hz).eqSymm
  · exact congrMul (.eqRefl (isP p))
      (val_mul (prime_of_isP ho) (Common.pos_of_one_le hH) (Common.pos_of_one_le hG))

-- ============================================================================
-- Section 2: Prime-weight and mask valuation-sum bridges and bounds
-- ============================================================================

theorem mask_val_sum_eq (N m : PTm 1) :
    Δ ⊢[PRAAx] ap2 (sumF (val (var 0) (Syn.shift m) * mask)) N (var 0) ≐ valSum N m := by
  apply sum_congr_bounded
  ipra_enter [_hi]
  rw [inst2_vars, exponentBody_at]
  change _ ⊢[PRAAx] val (var 0) (Syn.subst (fun i => var i.succ) m) * isP (var 0) ≐
    isP (var 0) * inst2 (val (var 0) (var 1)) (var 0) (Syn.subst (fun i => var i.succ) m)
  simp only [inst2, subst_val, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact mul_comm _ _

theorem primeLowerWeight_val_sum_eq (B L N m : PTm 1) :
    Δ ⊢[PRAAx] ap2 (sumF (val (var 0) (Syn.shift m) * primeLowerWeight B L)) N (var 0) ≐
      B * harmonicValSum B (fact L) N m :=
  (prime_lower_split (val (var 0) (Syn.shift m)) B L N).eqTrans
    (congrMul (.eqRefl B) (column_val_sum_eq B L N m))

theorem primeLowerWeight_val_sum_le_of_le_two_pow {B L N m K : PTm 1}
    (hm : Δ ⊢[PRAAx] le one m) (hub : Δ ⊢[PRAAx] le m (pw two K))
    (hB : Δ ⊢[PRAAx] le one B) (hL : Δ ⊢[PRAAx] le (B * N) L)
    (h3 : Δ ⊢[PRAAx] le (B * num 3) L) :
    Δ ⊢[PRAAx] le (ap2 (sumF (val (var 0) (Syn.shift m) * primeLowerWeight B L)) N (var 0))
      (K * harmonicUpper two B L) :=
  le_congr (primeLowerWeight_val_sum_eq B L N m).eqSymm (.eqRefl _)
    (harmonicValSum_le_of_le_two_pow hm hub hB hL h3)

theorem primeWeight_val_sum_eq (B L N m : PTm 1) :
    Δ ⊢[PRAAx] ap2 (sumF (val (var 0) (Syn.shift m) * primeWeight B L)) N (var 0) ≐
      B * harmonicValSum B (fact L) N m + fact L * valSum N m :=
  (prime_upper_split (val (var 0) (Syn.shift m)) B L N).eqTrans
    (congrAdd (congrMul (.eqRefl B) (column_val_sum_eq B L N m))
      (congrMul (.eqRefl (fact L)) (mask_val_sum_eq N m)))

theorem primeWeight_val_sum_le_of_le_two_pow {B L N m K : PTm 1}
    (hm : Δ ⊢[PRAAx] le one m) (hub : Δ ⊢[PRAAx] le m (pw two K))
    (hB : Δ ⊢[PRAAx] le one B) (hL : Δ ⊢[PRAAx] le (B * N) L)
    (h3 : Δ ⊢[PRAAx] le (B * num 3) L) :
    Δ ⊢[PRAAx] le (ap2 (sumF (val (var 0) (Syn.shift m) * primeWeight B L)) N (var 0))
      (K * (harmonicUpper two B L + fact L)) := by
  have h1 := harmonicValSum_le_of_le_two_pow hm hub hB hL h3
  have h2 := mul_le_mul_left (fact L) (valSum_le_of_le_two_pow (N := N) hm hub)
  have hsum := add_le_add₂ h1 h2
  exact le_congr (primeWeight_val_sum_eq B L N m).eqSymm (by ipra_ring) hsum

theorem primeWeight_val_sum_absorbed_le_of_le_two_pow {B L N m K : PTm 1}
    (hm : Δ ⊢[PRAAx] le one m) (hub : Δ ⊢[PRAAx] le m (pw two K))
    (hB16 : Δ ⊢[PRAAx] le (num 16) B) (hF4 : Δ ⊢[PRAAx] le (num 4 * B) (fact L))
    (hL : Δ ⊢[PRAAx] le (B * N) L) (h3 : Δ ⊢[PRAAx] le (B * num 3) L) :
    Δ ⊢[PRAAx] le (num 4 * ap2 (sumF (val (var 0) (Syn.shift m) * primeWeight B L)) N (var 0))
      (num 5 * K * harmonicUpper two B L) := by
  have hB4 : Δ ⊢[PRAAx] le (num 4) B := le_trans (by ipra_le!) hB16
  have hB1 : Δ ⊢[PRAAx] le one B := le_trans (Common.one_le_succ (num 3)) hB4
  have habs := (endpoint_valSum_le_harmonicValSum B (fact L) N m hB4 hF4).andE₁
  have hstep : Δ ⊢[PRAAx] le
      (num 4 * (B * harmonicValSum B (fact L) N m + fact L * valSum N m))
      (num 5 * (B * harmonicValSum B (fact L) N m)) := by
    ipra_le 4 * sl habs + 𝔞 (harmonicValSum B (fact L) N m) * sl hB16
  have hup := harmonicValSum_le_of_le_two_pow hm hub hB1 hL h3
  have h5 := le_trans hstep (mul_le_mul_left (num 5) hup)
  exact le_congr (congrMul (.eqRefl (num 4)) (primeWeight_val_sum_eq B L N m)).eqSymm
    (by ipra_ring) h5

-- ============================================================================
-- Section 3: Five-term multi-modulus valuation body and `H * G` collapse
-- ============================================================================

/-- Five-term prime-valuation linear combination matching the shape of `chargeBody`. -/
def multiChargeValBody (c₀ c₁ c₂ c₃ c₄ D_def H U G : PTm 1) : PTm 2 :=
  Syn.shift c₀ * val (var 0) (Syn.shift D_def) +
  (Syn.shift c₁ * val (var 0) (Syn.shift H) +
   Syn.shift c₂ * val (var 0) (Syn.shift U) +
   Syn.shift c₃ * val (var 0) (Syn.shift G) +
   Syn.shift c₄ * val (var 0) (Syn.shift (H * G)))

theorem multiChargeValBody_at (c₀ c₁ c₂ c₃ c₄ D_def H U G p : PTm 1) :
    inst2 (multiChargeValBody c₀ c₁ c₂ c₃ c₄ D_def H U G) p (var 0) =
      c₀ * val p D_def + (c₁ * val p H + c₂ * val p U + c₃ * val p G + c₄ * val p (H * G)) := by
  simp only [multiChargeValBody, inst2, PTm.subst_add, PTm.subst_mul, subst_val,
    subst_shift_unary, Syn.subst_var, Matrix.cons_val_zero]

theorem isP_mul_multiChargeValBody_collapse
    {c₀ c₁ c₂ c₃ c₄ D_def H U G p : PTm 1}
    (hH : Δ ⊢[PRAAx] le one H) (hG : Δ ⊢[PRAAx] le one G) :
    Δ ⊢[PRAAx] isP p * inst2 (multiChargeValBody c₀ c₁ c₂ c₃ c₄ D_def H U G) p (var 0) ≐
      isP p * (c₀ * val p D_def + (c₁ + c₄) * val p H + c₂ * val p U + (c₃ + c₄) * val p G) := by
  rw [multiChargeValBody_at]
  ipra_cases isP_01 p as [hz, ho] with [hH, hG]
  · exact (mul_eq_zero_of_left hz).eqTrans (mul_eq_zero_of_left hz).eqSymm
  · have hmul := val_mul (prime_of_isP ho) (Common.pos_of_one_le hH) (Common.pos_of_one_le hG)
    refine congrMul (.eqRefl (isP p)) ?_
    exact (congrAdd (.eqRefl _) (congrAdd (.eqRefl _) (congrMul (.eqRefl c₄) hmul))).eqTrans
      (by ipra_ring)

theorem column_multiCharge_sum_eq
    {c₀ c₁ c₂ c₃ c₄ D_def H U G B L N : PTm 1}
    (hH : Δ ⊢[PRAAx] le one H) (hG : Δ ⊢[PRAAx] le one G) :
    Δ ⊢[PRAAx]
      ap2 (sumF (multiChargeValBody c₀ c₁ c₂ c₃ c₄ D_def H U G * column B L)) N (var 0) ≐
      c₀ * harmonicValSum B (fact L) N D_def +
      (c₁ + c₄) * harmonicValSum B (fact L) N H +
      c₂ * harmonicValSum B (fact L) N U +
      (c₃ + c₄) * harmonicValSum B (fact L) N G := by
  have h0 := column_val_sum_eq (Δ := Δ) B L N D_def
  have h1 := column_val_sum_eq (Δ := Δ) B L N H
  have h2 := column_val_sum_eq (Δ := Δ) B L N U
  have h3 := column_val_sum_eq (Δ := Δ) B L N G
  have h4 := column_val_sum_eq (Δ := Δ) B L N (H * G)
  have hmul : Δ ⊢[PRAAx] harmonicValSum B (fact L) N (H * G) ≐
      harmonicValSum B (fact L) N H + harmonicValSum B (fact L) N G :=
    HarmonicWeightedValuationBounds.harmonicValSum_mul B (fact L) N hH hG
  have hlin : Δ ⊢[PRAAx]
      ap2 (sumF (multiChargeValBody c₀ c₁ c₂ c₃ c₄ D_def H U G * column B L)) N (var 0) ≐
      c₀ * ap2 (sumF (val (var 0) (Syn.shift D_def) * column B L)) N (var 0) +
      (c₁ * ap2 (sumF (val (var 0) (Syn.shift H) * column B L)) N (var 0) +
       c₂ * ap2 (sumF (val (var 0) (Syn.shift U) * column B L)) N (var 0) +
       c₃ * ap2 (sumF (val (var 0) (Syn.shift G) * column B L)) N (var 0) +
       c₄ * ap2 (sumF (val (var 0) (Syn.shift (H * G)) * column B L)) N (var 0)) := by
    ipra_sum_lin on N [_hi]
    simp only [inst2_vars, multiChargeValBody, Syn.shift, PTm.subst_mul]
    ipra_ring
  refine hlin.eqTrans ?_
  ipra_rw [h0, h1, h2, h3, h4, hmul]
  ipra_ring

theorem primeLowerWeight_multiCharge_sum_eq
    {c₀ c₁ c₂ c₃ c₄ D_def H U G B L N : PTm 1}
    (hH : Δ ⊢[PRAAx] le one H) (hG : Δ ⊢[PRAAx] le one G) :
    Δ ⊢[PRAAx]
      ap2 (sumF (multiChargeValBody c₀ c₁ c₂ c₃ c₄ D_def H U G * primeLowerWeight B L)) N (var 0) ≐
      B * (c₀ * harmonicValSum B (fact L) N D_def +
           (c₁ + c₄) * harmonicValSum B (fact L) N H +
           c₂ * harmonicValSum B (fact L) N U +
           (c₃ + c₄) * harmonicValSum B (fact L) N G) :=
  (prime_lower_split (multiChargeValBody c₀ c₁ c₂ c₃ c₄ D_def H U G) B L N).eqTrans
    (congrMul (.eqRefl B) (column_multiCharge_sum_eq hH hG))

private theorem valSum_mul_pos {N H G : PTm n}
    (hH : Γ ⊢[PRAAx] le one H) (hG : Γ ⊢[PRAAx] le one G) :
    Γ ⊢[PRAAx] valSum N (H * G) ≐ valSum N H + valSum N G := by
  ipra_induct N using [HarmonicWeightedValuationBounds.subst_valSum]
  · exact (sum_zero _ _).eqTrans
      ((congrAdd (sum_zero _ _) (sum_zero _ _)).eqTrans (add_zero zero)).eqSymm
  · ipra_step [ih] with [hH, hG] using [HarmonicWeightedValuationBounds.subst_valSum]
    ipra_scope j sh Δ' shifting [H, G]
    have hs1 := sum_succ' (Γ := Δ') (exponentBody (val (var 0) (var 1))) j (H' * G')
    have hs2 := sum_succ' (Γ := Δ') (exponentBody (val (var 0) (var 1))) j H'
    have hs3 := sum_succ' (Γ := Δ') (exponentBody (val (var 0) (var 1))) j G'
    have he1 : inst2 (exponentBody (val (var 0) (var 1))) j (H' * G') = isP j * val j (H' * G') := by
      rw [exponentBody_at]; simp only [inst2, subst_val, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
    have he2 : inst2 (exponentBody (val (var 0) (var 1))) j H' = isP j * val j H' := by
      rw [exponentBody_at]; simp only [inst2, subst_val, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
    have he3 : inst2 (exponentBody (val (var 0) (var 1))) j G' = isP j * val j G' := by
      rw [exponentBody_at]; simp only [inst2, subst_val, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [he1] at hs1; rw [he2] at hs2; rw [he3] at hs3
    have hstep := (isP_mul_val_mul_pos (p := j) hH hG).eqTrans (mul_add _ _ _)
    have hswap : ∀ {u₁ u₂ u₃ u₄ : PTm (n + 1)},
        Δ' ⊢[PRAAx] (u₁ + u₂) + (u₃ + u₄) ≐ (u₁ + u₃) + (u₂ + u₄) := by
      intros; ipra_ring
    exact hs1.eqTrans ((congrAdd ih hstep).eqTrans
      (hswap.eqTrans (congrAdd hs2.eqSymm hs3.eqSymm)))

theorem mask_multiCharge_sum_eq
    {c₀ c₁ c₂ c₃ c₄ D_def H U G N : PTm 1}
    (hH : Δ ⊢[PRAAx] le one H) (hG : Δ ⊢[PRAAx] le one G) :
    Δ ⊢[PRAAx]
      ap2 (sumF (multiChargeValBody c₀ c₁ c₂ c₃ c₄ D_def H U G * mask)) N (var 0) ≐
      c₀ * valSum N D_def +
      (c₁ + c₄) * valSum N H +
      c₂ * valSum N U +
      (c₃ + c₄) * valSum N G := by
  have h0 := mask_val_sum_eq (Δ := Δ) N D_def
  have h1 := mask_val_sum_eq (Δ := Δ) N H
  have h2 := mask_val_sum_eq (Δ := Δ) N U
  have h3 := mask_val_sum_eq (Δ := Δ) N G
  have h4 := mask_val_sum_eq (Δ := Δ) N (H * G)
  have hmul := valSum_mul_pos (N := N) hH hG
  have hlin : Δ ⊢[PRAAx]
      ap2 (sumF (multiChargeValBody c₀ c₁ c₂ c₃ c₄ D_def H U G * mask)) N (var 0) ≐
      c₀ * ap2 (sumF (val (var 0) (Syn.shift D_def) * mask)) N (var 0) +
      (c₁ * ap2 (sumF (val (var 0) (Syn.shift H) * mask)) N (var 0) +
       c₂ * ap2 (sumF (val (var 0) (Syn.shift U) * mask)) N (var 0) +
       c₃ * ap2 (sumF (val (var 0) (Syn.shift G) * mask)) N (var 0) +
       c₄ * ap2 (sumF (val (var 0) (Syn.shift (H * G)) * mask)) N (var 0)) := by
    ipra_sum_lin on N [_hi]
    simp only [inst2_vars, multiChargeValBody, Syn.shift, PTm.subst_mul]
    ipra_ring
  refine hlin.eqTrans ?_
  ipra_rw [h0, h1, h2, h3, h4, hmul]
  ipra_ring

theorem primeWeight_multiCharge_sum_eq
    {c₀ c₁ c₂ c₃ c₄ D_def H U G B L N : PTm 1}
    (hH : Δ ⊢[PRAAx] le one H) (hG : Δ ⊢[PRAAx] le one G) :
    Δ ⊢[PRAAx]
      ap2 (sumF (multiChargeValBody c₀ c₁ c₂ c₃ c₄ D_def H U G * primeWeight B L)) N (var 0) ≐
      B * (c₀ * harmonicValSum B (fact L) N D_def +
           (c₁ + c₄) * harmonicValSum B (fact L) N H +
           c₂ * harmonicValSum B (fact L) N U +
           (c₃ + c₄) * harmonicValSum B (fact L) N G) +
      fact L * (c₀ * valSum N D_def +
                (c₁ + c₄) * valSum N H +
                c₂ * valSum N U +
                (c₃ + c₄) * valSum N G) :=
  (prime_upper_split (multiChargeValBody c₀ c₁ c₂ c₃ c₄ D_def H U G) B L N).eqTrans
    (congrAdd (congrMul (.eqRefl B) (column_multiCharge_sum_eq hH hG))
      (congrMul (.eqRefl (fact L)) (mask_multiCharge_sum_eq hH hG)))

theorem column_multiCharge_sum_le
    {c₀ c₁ c₂ c₃ c₄ D_def H U G B L N K₀ K₁ K₂ K₃ : PTm 1}
    (hD1 : Δ ⊢[PRAAx] le one D_def) (hDb : Δ ⊢[PRAAx] le D_def (pw two K₀))
    (hH1 : Δ ⊢[PRAAx] le one H) (hHb : Δ ⊢[PRAAx] le H (pw two K₁))
    (hU1 : Δ ⊢[PRAAx] le one U) (hUb : Δ ⊢[PRAAx] le U (pw two K₂))
    (hG1 : Δ ⊢[PRAAx] le one G) (hGb : Δ ⊢[PRAAx] le G (pw two K₃))
    (hB : Δ ⊢[PRAAx] le one B) (hL : Δ ⊢[PRAAx] le (B * N) L)
    (h3 : Δ ⊢[PRAAx] le (B * num 3) L) :
    Δ ⊢[PRAAx]
      le (B * ap2 (sumF (multiChargeValBody c₀ c₁ c₂ c₃ c₄ D_def H U G * column B L)) N (var 0))
        ((c₀ * K₀ + (c₁ + c₄) * K₁ + c₂ * K₂ + (c₃ + c₄) * K₃) * harmonicUpper two B L) := by
  have u0 := mul_le_mul_left c₀ (harmonicValSum_le_of_le_two_pow hD1 hDb hB hL h3)
  have u1 := mul_le_mul_left (c₁ + c₄) (harmonicValSum_le_of_le_two_pow hH1 hHb hB hL h3)
  have u2 := mul_le_mul_left c₂ (harmonicValSum_le_of_le_two_pow hU1 hUb hB hL h3)
  have u3 := mul_le_mul_left (c₃ + c₄) (harmonicValSum_le_of_le_two_pow hG1 hGb hB hL h3)
  have hsum := add_le_add₂ (add_le_add₂ (add_le_add₂ u0 u1) u2) u3
  exact le_congr (congrMul (.eqRefl B) (column_multiCharge_sum_eq hH1 hG1)).eqSymm (.eqRefl _)
    (le_congr (by ipra_ring) (by ipra_ring) hsum)

theorem primeLowerWeight_multiCharge_sum_le
    {c₀ c₁ c₂ c₃ c₄ D_def H U G B L N K₀ K₁ K₂ K₃ : PTm 1}
    (hD1 : Δ ⊢[PRAAx] le one D_def) (hDb : Δ ⊢[PRAAx] le D_def (pw two K₀))
    (hH1 : Δ ⊢[PRAAx] le one H) (hHb : Δ ⊢[PRAAx] le H (pw two K₁))
    (hU1 : Δ ⊢[PRAAx] le one U) (hUb : Δ ⊢[PRAAx] le U (pw two K₂))
    (hG1 : Δ ⊢[PRAAx] le one G) (hGb : Δ ⊢[PRAAx] le G (pw two K₃))
    (hB : Δ ⊢[PRAAx] le one B) (hL : Δ ⊢[PRAAx] le (B * N) L)
    (h3 : Δ ⊢[PRAAx] le (B * num 3) L) :
    Δ ⊢[PRAAx]
      le (ap2 (sumF (multiChargeValBody c₀ c₁ c₂ c₃ c₄ D_def H U G * primeLowerWeight B L)) N (var 0))
        ((c₀ * K₀ + (c₁ + c₄) * K₁ + c₂ * K₂ + (c₃ + c₄) * K₃) * harmonicUpper two B L) :=
  le_congr (prime_lower_split (multiChargeValBody c₀ c₁ c₂ c₃ c₄ D_def H U G) B L N).eqSymm
    (.eqRefl _) (column_multiCharge_sum_le hD1 hDb hH1 hHb hU1 hUb hG1 hGb hB hL h3)

theorem primeWeight_multiCharge_sum_le
    {c₀ c₁ c₂ c₃ c₄ D_def H U G B L N K₀ K₁ K₂ K₃ : PTm 1}
    (hD1 : Δ ⊢[PRAAx] le one D_def) (hDb : Δ ⊢[PRAAx] le D_def (pw two K₀))
    (hH1 : Δ ⊢[PRAAx] le one H) (hHb : Δ ⊢[PRAAx] le H (pw two K₁))
    (hU1 : Δ ⊢[PRAAx] le one U) (hUb : Δ ⊢[PRAAx] le U (pw two K₂))
    (hG1 : Δ ⊢[PRAAx] le one G) (hGb : Δ ⊢[PRAAx] le G (pw two K₃))
    (hB : Δ ⊢[PRAAx] le one B) (hL : Δ ⊢[PRAAx] le (B * N) L)
    (h3 : Δ ⊢[PRAAx] le (B * num 3) L) :
    Δ ⊢[PRAAx]
      le (ap2 (sumF (multiChargeValBody c₀ c₁ c₂ c₃ c₄ D_def H U G * primeWeight B L)) N (var 0))
        ((c₀ * K₀ + (c₁ + c₄) * K₁ + c₂ * K₂ + (c₃ + c₄) * K₃) * (harmonicUpper two B L + fact L)) := by
  have hcol := column_multiCharge_sum_le (c₀ := c₀) (c₁ := c₁) (c₂ := c₂) (c₃ := c₃) (c₄ := c₄)
    hD1 hDb hH1 hHb hU1 hUb hG1 hGb hB hL h3
  have v0 := mul_le_mul_left c₀ (valSum_le_of_le_two_pow (N := N) hD1 hDb)
  have v1 := mul_le_mul_left (c₁ + c₄) (valSum_le_of_le_two_pow (N := N) hH1 hHb)
  have v2 := mul_le_mul_left c₂ (valSum_le_of_le_two_pow (N := N) hU1 hUb)
  have v3 := mul_le_mul_left (c₃ + c₄) (valSum_le_of_le_two_pow (N := N) hG1 hGb)
  have hmask : Δ ⊢[PRAAx]
      le (fact L * ap2 (sumF (multiChargeValBody c₀ c₁ c₂ c₃ c₄ D_def H U G * mask)) N (var 0))
        ((c₀ * K₀ + (c₁ + c₄) * K₁ + c₂ * K₂ + (c₃ + c₄) * K₃) * fact L) :=
    le_congr (congrMul (.eqRefl (fact L)) (mask_multiCharge_sum_eq hH1 hG1)).eqSymm
      (by ipra_ring) (mul_le_mul_left (fact L) (add_le_add₂ (add_le_add₂ (add_le_add₂ v0 v1) v2) v3))
  exact le_congr (prime_upper_split (multiChargeValBody c₀ c₁ c₂ c₃ c₄ D_def H U G) B L N).eqSymm
    (by ipra_ring) (add_le_add₂ hcol hmask)

-- ============================================================================
-- Section 4: End-to-end signed prime-ceiling `under` bound in `PRAModel`
-- ============================================================================

private theorem under_prescribed_of_budget
    (f : ZT 2) (a b : PTm 2) (B L D N : PTm 1)
    (hD : Δ ⊢[PRAAx] le one D)
    (hB : Δ ⊢[PRAAx] le one B)
    (hL : Δ ⊢[PRAAx] le (B * N) L)
    (hbud : Δ ⊢[PRAAx] zle (ZT.ofNat D * (primeSignedPrices f B L).sum N (var 0) +
        ZT.ofNat (ap2 (sumF (b * primeLowerWeight B L)) N (var 0)))
      (ZT.ofNat (ap2 (sumF (a * primeWeight B L)) N (var 0)))) :
    let X := RationalPrimeValuation.prescribed f (var 0) N
    Δ ⊢[PRAAx] under (IntOrder.zabs (RationalSupMetric.numeratorOf X))
      (RationalSupMetric.denominatorOf X) (D * (B * fact L))
      ⟨B * ap2 (sumF (a * column B L)) N (var 0) + fact L * ap2 (sumF (a * mask)) N (var 0),
       B * ap2 (sumF (b * column B L)) N (var 0)⟩ := by
  have hBF : Δ ⊢[PRAAx] le one (B * fact L) :=
    Common.one_le_mul _ _ hB (GammaEulerMesh.factorial_positive L)
  have hDBF : Δ ⊢[PRAAx] le one (D * (B * fact L)) :=
    Common.one_le_mul _ _ hD hBF
  have hpres := under_signed_prescribed f N B L hB hL
  have hup := prime_upper_split (Γ := Δ) a B L N
  have hlo := prime_lower_split (Γ := Δ) b B L N
  have hbud' : Δ ⊢[PRAAx]
      zle (ZT.ofNat D * (primeSignedPrices f B L).sum N (var 0) +
           ZT.ofNat (B * ap2 (sumF (b * column B L)) N (var 0)))
        (ZT.ofNat (B * ap2 (sumF (a * column B L)) N (var 0) +
                   fact L * ap2 (sumF (a * mask)) N (var 0))) :=
    IntOrder.zle_congr (by simp only [ZT.toZ_add, ZT.toZ_ofNat, natEq hlo])
      (by simp only [ZT.toZ_ofNat, natEq hup]) hbud
  refine under_scaled hBF hDBF hpres ?_
  ipra_zle 𝔞 (B * fact L) * zsl hbud'

theorem under_prescribed_of_row_bounds {M : PRAModel} {x : M.V}
    (f : ZT 2) (a b : PTm 2) (B L D N : PTm 1)
    (hD : le one D ∈ theory M x)
    (hB : le one B ∈ theory M x)
    (hL : le (B * N) L ∈ theory M x)
    (hrows : ∀ p : PTm 1, lt p N ∈ theory M x →
      (prime p ⟶ zle (ZT.ofNat D * f.subst ![p, var 0] + ZT.ofNat (inst2 b p (var 0)))
        (ZT.ofNat (inst2 a p (var 0)))) ∈ theory M x) :
    let X := RationalPrimeValuation.prescribed f (var 0) N
    under (IntOrder.zabs (RationalSupMetric.numeratorOf X))
      (RationalSupMetric.denominatorOf X) (D * (B * fact L))
      ⟨B * ap2 (sumF (a * column B L)) N (var 0) + fact L * ap2 (sumF (a * mask)) N (var 0),
       B * ap2 (sumF (b * column B L)) N (var 0)⟩ ∈ theory M x := by
  have hbud := signed_prime_budget f a b B L D N hrows
  ipra_derive [hD, hB, hL, hbud]
  exact under_prescribed_of_budget f a b B L D N hD hB hL hbud

#print axioms valSum_le_of_le_two_pow
#print axioms isP_mul_val_pw_self
#print axioms isP_mul_val_mul_pos
#print axioms mask_val_sum_eq
#print axioms primeLowerWeight_val_sum_eq
#print axioms primeLowerWeight_val_sum_le_of_le_two_pow
#print axioms primeWeight_val_sum_eq
#print axioms primeWeight_val_sum_le_of_le_two_pow
#print axioms primeWeight_val_sum_absorbed_le_of_le_two_pow
#print axioms multiChargeValBody_at
#print axioms isP_mul_multiChargeValBody_collapse
#print axioms column_multiCharge_sum_eq
#print axioms primeLowerWeight_multiCharge_sum_eq
#print axioms mask_multiCharge_sum_eq
#print axioms primeWeight_multiCharge_sum_eq
#print axioms column_multiCharge_sum_le
#print axioms primeLowerWeight_multiCharge_sum_le
#print axioms primeWeight_multiCharge_sum_le
#print axioms under_prescribed_of_row_bounds

end LeanProofs.IPRA.Analysis.SignedPrimeCeilingAndMultiModulusBounds
