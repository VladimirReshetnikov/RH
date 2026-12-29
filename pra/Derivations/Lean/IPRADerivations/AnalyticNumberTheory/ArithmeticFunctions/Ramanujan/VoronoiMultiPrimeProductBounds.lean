import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Factorization.WeightedValuationSums
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.VoronoiLargePrimeAndCoprimeBounds

/-! # Multi-prime product bounds, amplified weighted valuations, and stabilization for Voronoi twists

Extends `WeightedValuationSums.lean` and `VoronoiLargePrimeAndCoprimeBounds.lean` to prove:
1. Multi-prime product divisibility and global binary-exponent sum ceilings for
   `NewtonUnitMatrix.term N e` and `NewtonUnitMatrix.charge N t`:
   - `product_dvd_term_of_primewiseDvd`, `product_le_termBinaryBound_of_primewiseDvd_term`,
     `exponentSum_le_termValBound_of_primewiseDvd_term`
   - `product_dvd_charge_of_primewiseDvd`, `product_le_chargeBinaryBound_of_primewiseDvd_charge`,
     `exponentSum_le_chargeValBound_of_primewiseDvd_charge`
2. Amplified `(N + t + 3)^20` weighted prime-valuation comparison from `term N e` to `charge N t`:
   - `amplified_weightedValSum_term_le_charge`
   - `amplified_weightedExponentSum_le_charge_of_primewiseDvd_term`
3. Prime support (`FactorialSupport.below`), exact `FactorVector.R` reconstruction, and
   `weightedValSum` stabilization above `termBinaryBound` and `chargeBinaryBound`:
   - `term_below_of_gt_binaryBound`, `charge_below_of_gt_binaryBound`
   - `term_reconstruct_of_gt_binaryBound`, `charge_reconstruct_of_gt_binaryBound`
   - `weightedValSum_term_stabilizes`, `weightedValSum_charge_stabilizes`

Placed strictly outside `GRH/` with zero `GRH/` direct or transitive imports. -/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.AnalyticNumberTheory.Voronoi

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.FactorialSupport (below below_of_lt)
open LeanProofs.IPRA.AnalyticNumberTheory.FactorVector (R reconstruct_of_below)
open LeanProofs.IPRA.AnalyticNumberTheory.NewtonUnitMatrix
  (term charge term_val_le_charge)
open LeanProofs.IPRA.AnalyticNumberTheory.PrimePowerProduct (product)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (val isP isP_01 prime_of_isP)
open LeanProofs.IPRA.AnalyticNumberTheory.WeightedValuationSums
  (exponentSum primewiseDvd weightedExponentSum weightedValBody weightedValBody_at
   weightedValSum product_dvd_of_primewiseDvd product_le_of_primewiseDvd
   exponentSum_le_of_primewiseDvd_two_pow weightedValSum_lower_of_primewiseDvd
   weightedValSum_stabilizes_of_below subst_weightedValSum)

variable {n : ℕ} {Γ : List (Fm PTm n)}

-- ============================================================================
-- Section 1: Multi-prime product divisibility & global exponent-sum ceilings
-- ============================================================================

theorem product_dvd_term_of_primewiseDvd {f : PTm 2} {N e M x : PTm n}
    (hN : Γ ⊢[PRAAx] le (num 6) N) (he : Γ ⊢[PRAAx] le one e)
    (hd : Γ ⊢[PRAAx] primewiseDvd f M x (term N e)) :
    Γ ⊢[PRAAx] dvd (product f x M) (term N e) :=
  product_dvd_of_primewiseDvd (term_pos_and_le_binaryBound hN he (le_refl e)).andE₁ hd

theorem product_le_termBinaryBound_of_primewiseDvd_term {f : PTm 2} {N e t M x : PTm n}
    (hN : Γ ⊢[PRAAx] le (num 6) N) (he : Γ ⊢[PRAAx] le one e) (het : Γ ⊢[PRAAx] le e t)
    (hd : Γ ⊢[PRAAx] primewiseDvd f M x (term N e)) :
    Γ ⊢[PRAAx] le (product f x M) (termBinaryBound N t) := by
  have hb := term_pos_and_le_binaryBound hN he het
  exact le_trans (product_le_of_primewiseDvd hb.andE₁ hd) hb.andE₂

theorem exponentSum_le_termValBound_of_primewiseDvd_term {f : PTm 2} {N e t M x : PTm n}
    (hN : Γ ⊢[PRAAx] le (num 6) N) (he : Γ ⊢[PRAAx] le one e) (het : Γ ⊢[PRAAx] le e t)
    (hd : Γ ⊢[PRAAx] primewiseDvd f M x (term N e)) :
    Γ ⊢[PRAAx] le (exponentSum f M x) (termValBound N t) := by
  have hb := term_pos_and_le_binaryBound hN he het
  exact exponentSum_le_of_primewiseDvd_two_pow hb.andE₁ hb.andE₂ hd

theorem product_dvd_charge_of_primewiseDvd {f : PTm 2} {N t M x : PTm n}
    (hN : Γ ⊢[PRAAx] le (num 6) N)
    (hd : Γ ⊢[PRAAx] primewiseDvd f M x (charge N t)) :
    Γ ⊢[PRAAx] dvd (product f x M) (charge N t) :=
  product_dvd_of_primewiseDvd (charge_pos_and_le_binaryBound (t := t) hN).andE₁ hd

theorem product_le_chargeBinaryBound_of_primewiseDvd_charge {f : PTm 2} {N t M x : PTm n}
    (hN : Γ ⊢[PRAAx] le (num 6) N)
    (hd : Γ ⊢[PRAAx] primewiseDvd f M x (charge N t)) :
    Γ ⊢[PRAAx] le (product f x M) (chargeBinaryBound N t) := by
  have hb := charge_pos_and_le_binaryBound (t := t) hN
  exact le_trans (product_le_of_primewiseDvd hb.andE₁ hd) hb.andE₂

theorem exponentSum_le_chargeValBound_of_primewiseDvd_charge {f : PTm 2} {N t M x : PTm n}
    (hN : Γ ⊢[PRAAx] le (num 6) N)
    (hd : Γ ⊢[PRAAx] primewiseDvd f M x (charge N t)) :
    Γ ⊢[PRAAx] le (exponentSum f M x) (chargeValBound N t) := by
  have hb := charge_pos_and_le_binaryBound (t := t) hN
  exact exponentSum_le_of_primewiseDvd_two_pow hb.andE₁ hb.andE₂ hd

-- ============================================================================
-- Section 2: Amplified `(N + t + 3)^20` weighted prime-valuation comparison
-- ============================================================================

theorem amplified_weightedValSum_term_le_charge (w : PTm 2) {N e t : PTm n}
    (M z : PTm n) (hN : Γ ⊢[PRAAx] le (num 6) N) (he : Γ ⊢[PRAAx] le one e)
    (het : Γ ⊢[PRAAx] lt e t) :
    Γ ⊢[PRAAx] le (pw (N + t + num 3) (num 20) * weightedValSum w M (term N e) z)
      (weightedValSum w M (charge N t) z) := by
  ipra_induct M using [subst_weightedValSum, pw, subst_ap2, PTm.subst_add, PTm.subst_mul]
  · have h1 := sum_zero (Γ := Γ) (weightedValBody w) (pairT (term N e) z)
    have h2 := sum_zero (Γ := Γ) (weightedValBody w) (pairT (charge N t) z)
    exact le_congr ((congrMul (.eqRefl _) h1).eqTrans (mul_zero _)).eqSymm
      h2.eqSymm (le_refl zero)
  · ipra_step [ih] with [hN, he, het] using
      [subst_weightedValSum, pw, subst_ap2, PTm.subst_add, PTm.subst_mul]
    ipra_scope j sh Δ shifting [N, e, t, z]
    let A := pw (N' + t' + num 3) (num 20)
    have hs1 := sum_succ' (Γ := Δ) (weightedValBody w) j (pairT (term N' e') z')
    have hs2 := sum_succ' (Γ := Δ) (weightedValBody w) j (pairT (charge N' t') z')
    have hlhs : Δ ⊢[PRAAx] A * weightedValSum w (succ j) (term N' e') z' ≐
        A * weightedValSum w j (term N' e') z' +
        A * inst2 (weightedValBody w) j (pairT (term N' e') z') :=
      (congrMul (.eqRefl A) hs1).eqTrans (mul_add _ _ _)
    refine le_congr hlhs.eqSymm hs2.eqSymm (add_le_add₂ ih ?_)
    refine le_congr
      (congrMul (.eqRefl A) (weightedValBody_at w j (term N' e') z')).eqSymm
      (weightedValBody_at w j (charge N' t') z').eqSymm ?_
    ipra_cases isP_01 j as [hz, ho] with [hN, he, het]
    · exact le_congr
        ((congrMul (.eqRefl A) (congrMul (congrMul hz (.eqRefl _)) (.eqRefl _))).eqTrans (by ipra_ring)).eqSymm
        ((congrMul (congrMul hz (.eqRefl _)) (.eqRefl _)).eqTrans (by ipra_ring)).eqSymm
        (le_refl zero)
    · have hp2 : _ ⊢[PRAAx] le two j := (prime_of_isP ho).andE₁
      have hamp : _ ⊢[PRAAx] le (A * val j (term N' e')) (val j (charge N' t')) :=
        term_val_le_charge hN hp2 he het
      have hmul := mul_le_mul_right (inst2 w j z') (mul_le_mul_left (isP j) hamp)
      exact le_congr (by ipra_ring) (by ipra_ring) hmul

theorem amplified_weightedExponentSum_le_charge_of_primewiseDvd_term
    (f w : PTm 2) {N e t M x z : PTm n}
    (hN : Γ ⊢[PRAAx] le (num 6) N) (he : Γ ⊢[PRAAx] le one e) (het : Γ ⊢[PRAAx] lt e t)
    (hd : Γ ⊢[PRAAx] primewiseDvd f M x (term N e)) :
    Γ ⊢[PRAAx] le (pw (N + t + num 3) (num 20) * weightedExponentSum f w M x z)
      (weightedValSum w M (charge N t) z) := by
  have h1 := weightedValSum_lower_of_primewiseDvd f w (z := z)
    (term_pos_and_le_binaryBound hN he (le_of_lt het)).andE₁ hd
  exact le_trans (mul_le_mul_left _ h1)
    (amplified_weightedValSum_term_le_charge w M z hN he het)

-- ============================================================================
-- Section 3: Prime support, `FactorVector.R` reconstruction, and stabilization
-- ============================================================================

theorem term_below_of_gt_binaryBound {N e t M : PTm n}
    (hN : Γ ⊢[PRAAx] le (num 6) N) (he : Γ ⊢[PRAAx] le one e) (het : Γ ⊢[PRAAx] le e t)
    (hgt : Γ ⊢[PRAAx] lt (termBinaryBound N t) M) :
    Γ ⊢[PRAAx] below (term N e) M := by
  have hb := term_pos_and_le_binaryBound hN he het
  exact below_of_lt hb.andE₁ (lt_of_le_of_lt hb.andE₂ hgt)

theorem charge_below_of_gt_binaryBound {N t M : PTm n}
    (hN : Γ ⊢[PRAAx] le (num 6) N) (hgt : Γ ⊢[PRAAx] lt (chargeBinaryBound N t) M) :
    Γ ⊢[PRAAx] below (charge N t) M := by
  have hb := charge_pos_and_le_binaryBound (t := t) hN
  exact below_of_lt hb.andE₁ (lt_of_le_of_lt hb.andE₂ hgt)

theorem term_reconstruct_of_gt_binaryBound {N e t M : PTm n}
    (hN : Γ ⊢[PRAAx] le (num 6) N) (he : Γ ⊢[PRAAx] le one e) (het : Γ ⊢[PRAAx] le e t)
    (hgt : Γ ⊢[PRAAx] lt (termBinaryBound N t) M) :
    Γ ⊢[PRAAx] R M (term N e) ≐ term N e :=
  reconstruct_of_below (term_pos_and_le_binaryBound hN he het).andE₁
    (term_below_of_gt_binaryBound hN he het hgt)

theorem charge_reconstruct_of_gt_binaryBound {N t M : PTm n}
    (hN : Γ ⊢[PRAAx] le (num 6) N) (hgt : Γ ⊢[PRAAx] lt (chargeBinaryBound N t) M) :
    Γ ⊢[PRAAx] R M (charge N t) ≐ charge N t :=
  reconstruct_of_below (charge_pos_and_le_binaryBound (t := t) hN).andE₁
    (charge_below_of_gt_binaryBound hN hgt)

theorem weightedValSum_term_stabilizes (w : PTm 2) {N e t M M' : PTm n} (z : PTm n)
    (hN : Γ ⊢[PRAAx] le (num 6) N) (he : Γ ⊢[PRAAx] le one e) (het : Γ ⊢[PRAAx] le e t)
    (hgt : Γ ⊢[PRAAx] lt (termBinaryBound N t) M) (hle : Γ ⊢[PRAAx] le M M') :
    Γ ⊢[PRAAx] weightedValSum w M' (term N e) z ≐ weightedValSum w M (term N e) z :=
  weightedValSum_stabilizes_of_below w z (term_pos_and_le_binaryBound hN he het).andE₁
    (term_below_of_gt_binaryBound hN he het hgt) hle

theorem weightedValSum_charge_stabilizes (w : PTm 2) {N t M M' : PTm n} (z : PTm n)
    (hN : Γ ⊢[PRAAx] le (num 6) N) (hgt : Γ ⊢[PRAAx] lt (chargeBinaryBound N t) M)
    (hle : Γ ⊢[PRAAx] le M M') :
    Γ ⊢[PRAAx] weightedValSum w M' (charge N t) z ≐ weightedValSum w M (charge N t) z :=
  weightedValSum_stabilizes_of_below w z (charge_pos_and_le_binaryBound (t := t) hN).andE₁
    (charge_below_of_gt_binaryBound hN hgt) hle

#print axioms product_dvd_term_of_primewiseDvd
#print axioms product_le_termBinaryBound_of_primewiseDvd_term
#print axioms exponentSum_le_termValBound_of_primewiseDvd_term
#print axioms product_dvd_charge_of_primewiseDvd
#print axioms product_le_chargeBinaryBound_of_primewiseDvd_charge
#print axioms exponentSum_le_chargeValBound_of_primewiseDvd_charge
#print axioms amplified_weightedValSum_term_le_charge
#print axioms amplified_weightedExponentSum_le_charge_of_primewiseDvd_term
#print axioms term_below_of_gt_binaryBound
#print axioms charge_below_of_gt_binaryBound
#print axioms term_reconstruct_of_gt_binaryBound
#print axioms charge_reconstruct_of_gt_binaryBound
#print axioms weightedValSum_term_stabilizes
#print axioms weightedValSum_charge_stabilizes

end LeanProofs.IPRA.AnalyticNumberTheory.Voronoi
