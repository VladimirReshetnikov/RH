import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.ValuationBounds
import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.NaturalAgreement
import IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalPrimeIntegralSum
import IPRADerivations.Core.OrderTactics
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalHalfNinthProductLower

/-! # Valuation from a congruence with an integral multiple

A comparison after multiplication by a positive integer D recovers
integrality already at the precision v_p(D). -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.Analysis.RationalPrimeDivisibility

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory
open Primes (prime)
open RationalPrimeValuation (nonzero)
open GaussianRationalSyntheticBounds (natCode)
open RationalDeterminantPrimeIntegral (integral denominator_valuation_zero)
open RationalNormalForm (wellFormed)
open RationalArithmetic (multiply multiply_guard add negative)
open Valuation (val)
open ValuationAdd (le_val_of_dvd dvd_of_le_val)
open LeanProofs.IPRA.Foundations.GapDecision (zabs_ofNat)
local notation "ν" => RationalPrimeValuation.value

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem restore_difference (x y : PTm n) (hx : Γ ⊢[PRAAx] wellFormed x) :
    Γ ⊢[PRAAx] add (add x (negative y)) y ≐ x :=
  (RationalAlgebra.swap_tail _ _ _).eqTrans (RationalHalfNinthProductLower.add_negative_cancel _ _ hx)

theorem price_of_residue (p k x y : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hx : Γ ⊢[PRAAx] wellFormed x) (h : Γ ⊢[PRAAx] agreesAt p k x y)
    (hy : Γ ⊢[PRAAx] sDivisible p k y) :
    Γ ⊢[PRAAx] nonzero x ⟶ zle (ZT.ofNat k) (ν p x) := by
  have z := sDivisible_congr p k (restore_difference x y hx) (sDivisible_add hp h hy)
  have den := denominator_valuation_zero p x hp z.andE₁
  ipra_enter [nz] with [hp,z,den]
  have bound := le_val_of_dvd hp.andE₁ (Common.pos_of_one_le nz) z.andE₂
  exact le_congr ((congrAdd (.eqRefl _) den).eqTrans (add_zero _)).eqSymm
    (add_zero _).eqSymm bound

#print axioms restore_difference
#print axioms price_of_residue

theorem price_of_multiple (p d k x y : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hx : Γ ⊢[PRAAx] wellFormed x) (hy : Γ ⊢[PRAAx] integral p y)
    (prec : Γ ⊢[PRAAx] le (val p d) k)
    (h : Γ ⊢[PRAAx] agreesAt p k x (multiply (natCode d) y)) :
    Γ ⊢[PRAAx] nonzero x ⟶ zle (ZT.ofNat (val p d)) (ν p x) := by
  have a := dvd_of_le_val hp.andE₁ (le_refl (val p d))
  have b := sDivisible_normalize hp (le_refl one) (ValuationMul.not_dvd_one hp.andE₁)
    (dvd_congr (zabs_ofNat _).eqSymm a)
  exact price_of_residue _ _ _ _ hp hx (sDivisible_mono hp prec h)
    (sDivisible_congr_exp _ _ (add_zero _) (sDivisible_multiply hp b (sDivisible_zero_exp hy)))

#print axioms price_of_multiple

theorem integral_of_cleared_agreement (p D x y : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hd : Γ ⊢[PRAAx] le one D)
    (hx : Γ ⊢[PRAAx] wellFormed x) (hy : Γ ⊢[PRAAx] integral p y)
    (eq : Γ ⊢[PRAAx] agreesAt p (val p D) (multiply (natCode D) x) (multiply (natCode D) y)) :
    Γ ⊢[PRAAx] integral p x := by
  have h := price_of_multiple p D (val p D) _ y hp (multiply_guard _ _) hy
    (le_refl _) eq
  refine RationalPrimeIntegralSum.integral_of_nonnegative _ _ hp hx ?_
  ipra_enter [nz] with [hp,hd,h]
  have v := natural_multiple_value p D x hp hd nz
  have price := h.impE v.andE₁
  ipra_zle zsl price with -ZT.toZ_eq v.andE₂

#print axioms integral_of_cleared_agreement

end LeanProofs.IPRA.Analysis.RationalPrimeDivisibility
