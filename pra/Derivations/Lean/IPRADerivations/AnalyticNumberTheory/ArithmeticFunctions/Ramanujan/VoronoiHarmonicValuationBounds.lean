import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.HarmonicWeightedValuationBounds
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.VoronoiMultiPrimeProductBounds

/-! # Harmonic-logarithm weighted valuation bounds for Voronoi twists

Combines `HarmonicWeightedValuationBounds` and `VoronoiMultiPrimeProductBounds` to prove:
1. Unconditional binary-ceiling upper bounds on `harmonicValSum` for
   `NewtonUnitMatrix.term N e` and `NewtonUnitMatrix.charge N t` at any cutoff `M`
   with horizon `B * M ≤ L` and `B * 3 ≤ L` (no `M > binaryBound` or `L ≥ B * charge` needed):
   - `harmonicValSum_term_le`, `harmonicValSum_charge_le`, `column_charge_sum_le`.
2. `(N + t + 3)^20`-amplified harmonic-logarithm lower bounds from `primewiseDvd`:
   - `amplified_harmonicValSum_term_le_charge`,
   - `amplified_harmonicExponentSum_le_charge_of_primewiseDvd_term`,
   - `amplified_logNum_two_exponentSum_le_charge`.
3. Two-sided `RationalLogarithmRate.under` bounds:
   - `under_reciprocal_term`, `under_reciprocal_charge` (at any cutoff `M` with `B * M ≤ L`),
   - `under_term_of_gt_binaryBound`, `under_charge_of_gt_binaryBound`,
     `under_charge_absorbed_of_gt_binaryBound` (above `termBinaryBound` / `chargeBinaryBound`).

Placed strictly outside `GRH/` with zero `GRH/` direct or transitive imports. -/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.AnalyticNumberTheory.Voronoi

open_ipra
open LeanProofs.IPRA.Analysis.HarmonicWeightedValuationBounds
  (column_val_sum_eq harmonicExponentSum harmonicValSum harmonicValSum_le_of_le_two_pow
   harmonicValSum_lower_of_primewiseDvd logNum_two_mul_exponentSum_le
   under_reciprocal_of_pos under_smooth_absorbed_of_below under_smooth_of_below valSum)
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.Analysis.RationalLogarithmRate (harmonicUpper under)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderHarmonicBound (logNum)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainWeight (column)
open LeanProofs.IPRA.AnalyticNumberTheory.NewtonUnitMatrix (term charge)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (val)
open LeanProofs.IPRA.AnalyticNumberTheory.WeightedValuationSums
  (exponentSum primewiseDvd)

variable {n : ℕ} {Γ : List (Fm PTm n)}

-- ============================================================================
-- Section 1: Unconditional binary-ceiling upper bounds on `harmonicValSum`
-- ============================================================================

theorem harmonicValSum_term_le {N e t M B L : PTm n}
    (hN : Γ ⊢[PRAAx] le (num 6) N) (he : Γ ⊢[PRAAx] le one e) (het : Γ ⊢[PRAAx] le e t)
    (hB : Γ ⊢[PRAAx] le one B) (hL : Γ ⊢[PRAAx] le (B * M) L)
    (h3 : Γ ⊢[PRAAx] le (B * num 3) L) :
    Γ ⊢[PRAAx] le (B * harmonicValSum B (fact L) M (term N e))
      (termValBound N t * harmonicUpper two B L) := by
  have hb := term_pos_and_le_binaryBound hN he het
  exact harmonicValSum_le_of_le_two_pow hb.andE₁ hb.andE₂ hB hL h3

theorem harmonicValSum_charge_le {N t M B L : PTm n}
    (hN : Γ ⊢[PRAAx] le (num 6) N)
    (hB : Γ ⊢[PRAAx] le one B) (hL : Γ ⊢[PRAAx] le (B * M) L)
    (h3 : Γ ⊢[PRAAx] le (B * num 3) L) :
    Γ ⊢[PRAAx] le (B * harmonicValSum B (fact L) M (charge N t))
      (chargeValBound N t * harmonicUpper two B L) := by
  have hb := charge_pos_and_le_binaryBound (t := t) hN
  exact harmonicValSum_le_of_le_two_pow hb.andE₁ hb.andE₂ hB hL h3

theorem column_charge_sum_le {Δ : List (Fm PTm 1)} {N t M B L : PTm 1}
    (hN : Δ ⊢[PRAAx] le (num 6) N)
    (hB : Δ ⊢[PRAAx] le one B) (hL : Δ ⊢[PRAAx] le (B * M) L)
    (h3 : Δ ⊢[PRAAx] le (B * num 3) L) :
    Δ ⊢[PRAAx] le (B * ap2 (sumF (val (var 0) (Syn.shift (charge N t)) * column B L)) M (var 0))
      (chargeValBound N t * harmonicUpper two B L) :=
  le_congr (congrMul (.eqRefl B) (column_val_sum_eq B L M (charge N t))).eqSymm (.eqRefl _)
    (harmonicValSum_charge_le hN hB hL h3)

-- ============================================================================
-- Section 2: `(N + t + 3)^20`-amplified harmonic-logarithm lower bounds
-- ============================================================================

theorem amplified_harmonicValSum_term_le_charge (B F : PTm n) {N e t M : PTm n}
    (hN : Γ ⊢[PRAAx] le (num 6) N) (he : Γ ⊢[PRAAx] le one e)
    (het : Γ ⊢[PRAAx] lt e t) :
    Γ ⊢[PRAAx] le (pw (N + t + num 3) (num 20) * harmonicValSum B F M (term N e))
      (harmonicValSum B F M (charge N t)) :=
  amplified_weightedValSum_term_le_charge
    LeanProofs.IPRA.Analysis.HarmonicWeightedValuationBounds.harmonicLogWeight
    M (pairT B F) hN he het

theorem amplified_harmonicExponentSum_le_charge_of_primewiseDvd_term
    (B F : PTm n) (f : PTm 2) {N e t M x : PTm n}
    (hN : Γ ⊢[PRAAx] le (num 6) N) (he : Γ ⊢[PRAAx] le one e) (het : Γ ⊢[PRAAx] lt e t)
    (hd : Γ ⊢[PRAAx] primewiseDvd f M x (term N e)) :
    Γ ⊢[PRAAx] le (pw (N + t + num 3) (num 20) * harmonicExponentSum B F f M x)
      (harmonicValSum B F M (charge N t)) := by
  have h1 := harmonicValSum_lower_of_primewiseDvd B F f
    (term_pos_and_le_binaryBound hN he (le_of_lt het)).andE₁ hd
  exact le_trans (mul_le_mul_left _ h1)
    (amplified_harmonicValSum_term_le_charge B F hN he het)

theorem amplified_logNum_two_exponentSum_le_charge
    (B F : PTm n) (f : PTm 2) {N e t M x : PTm n}
    (hN : Γ ⊢[PRAAx] le (num 6) N) (he : Γ ⊢[PRAAx] le one e) (het : Γ ⊢[PRAAx] lt e t)
    (hd : Γ ⊢[PRAAx] primewiseDvd f M x (term N e)) :
    Γ ⊢[PRAAx] le (pw (N + t + num 3) (num 20) * (logNum B F two * exponentSum f M x))
      (harmonicValSum B F M (charge N t)) :=
  le_trans (mul_le_mul_left _ (logNum_two_mul_exponentSum_le B F f M x))
    (amplified_harmonicExponentSum_le_charge_of_primewiseDvd_term B F f hN he het hd)

-- ============================================================================
-- Section 3: Two-sided `RationalLogarithmRate.under` bounds
-- ============================================================================

theorem under_reciprocal_term {N e t M B L : PTm n}
    (hN : Γ ⊢[PRAAx] le (num 6) N) (he : Γ ⊢[PRAAx] le one e) (het : Γ ⊢[PRAAx] le e t)
    (hB : Γ ⊢[PRAAx] le one B) (hL : Γ ⊢[PRAAx] le (B * M) L) :
    Γ ⊢[PRAAx] under one (term N e) (fact L)
      (- ZT.ofNat (harmonicValSum B (fact L) M (term N e))) :=
  under_reciprocal_of_pos (term_pos_and_le_binaryBound hN he het).andE₁ hB hL

theorem under_reciprocal_charge {N t M B L : PTm n}
    (hN : Γ ⊢[PRAAx] le (num 6) N)
    (hB : Γ ⊢[PRAAx] le one B) (hL : Γ ⊢[PRAAx] le (B * M) L) :
    Γ ⊢[PRAAx] under one (charge N t) (fact L)
      (- ZT.ofNat (harmonicValSum B (fact L) M (charge N t))) :=
  under_reciprocal_of_pos (charge_pos_and_le_binaryBound (t := t) hN).andE₁ hB hL

theorem under_term_of_gt_binaryBound {N e t M B L : PTm n}
    (hN : Γ ⊢[PRAAx] le (num 6) N) (he : Γ ⊢[PRAAx] le one e) (het : Γ ⊢[PRAAx] le e t)
    (hgt : Γ ⊢[PRAAx] lt (termBinaryBound N t) M)
    (hB : Γ ⊢[PRAAx] le one B) (hL : Γ ⊢[PRAAx] le (B * M) L) :
    Γ ⊢[PRAAx] under (term N e) one (B * fact L)
      (ZT.ofNat (B * harmonicValSum B (fact L) M (term N e) + fact L * valSum M (term N e))) :=
  under_smooth_of_below (term_pos_and_le_binaryBound hN he het).andE₁
    (term_below_of_gt_binaryBound hN he het hgt) hB hL

theorem under_charge_of_gt_binaryBound {N t M B L : PTm n}
    (hN : Γ ⊢[PRAAx] le (num 6) N) (hgt : Γ ⊢[PRAAx] lt (chargeBinaryBound N t) M)
    (hB : Γ ⊢[PRAAx] le one B) (hL : Γ ⊢[PRAAx] le (B * M) L) :
    Γ ⊢[PRAAx] under (charge N t) one (B * fact L)
      (ZT.ofNat (B * harmonicValSum B (fact L) M (charge N t) + fact L * valSum M (charge N t))) :=
  under_smooth_of_below (charge_pos_and_le_binaryBound (t := t) hN).andE₁
    (charge_below_of_gt_binaryBound hN hgt) hB hL

theorem under_charge_absorbed_of_gt_binaryBound {N t M B L : PTm n}
    (hN : Γ ⊢[PRAAx] le (num 6) N) (hgt : Γ ⊢[PRAAx] lt (chargeBinaryBound N t) M)
    (hB : Γ ⊢[PRAAx] le (num 4) B) (hF : Γ ⊢[PRAAx] le (num 4 * B) (fact L))
    (hL : Γ ⊢[PRAAx] le (B * M) L) :
    Γ ⊢[PRAAx] under (charge N t) one (B * fact L)
      (ZT.ofNat ((B + num 4) * harmonicValSum B (fact L) M (charge N t))) :=
  under_smooth_absorbed_of_below (charge_pos_and_le_binaryBound (t := t) hN).andE₁
    (charge_below_of_gt_binaryBound hN hgt) hB hF hL

#print axioms harmonicValSum_term_le
#print axioms harmonicValSum_charge_le
#print axioms column_charge_sum_le
#print axioms amplified_harmonicValSum_term_le_charge
#print axioms amplified_harmonicExponentSum_le_charge_of_primewiseDvd_term
#print axioms amplified_logNum_two_exponentSum_le_charge
#print axioms under_reciprocal_term
#print axioms under_reciprocal_charge
#print axioms under_term_of_gt_binaryBound
#print axioms under_charge_of_gt_binaryBound
#print axioms under_charge_absorbed_of_gt_binaryBound

end LeanProofs.IPRA.AnalyticNumberTheory.Voronoi
