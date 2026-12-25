import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Totient.Totatives
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.CofactorInverse
import IPRADerivations.Core.Chain

/-! # Reflection and equality tests for modular units

Reflection preserves the reduced units. In the row indexed by the inverse
of v, the tests for residues 1 and N−1 select v and N−v, respectively.
The two tests are allowed to select the same index. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.UnitReflection

open_ipra
open ModularArithmetic (inverseResidue inverse_residue_mul)

variable {n : ℕ} {Γ : List (Fm PTm n)} {N s v i b : PTm n}

theorem reflected (hN : Γ ⊢[PRAAx] le two N) (hs : Γ ⊢[PRAAx] lt s N)
    (us : Γ ⊢[PRAAx] gcd s N ≐ one) :
    Γ ⊢[PRAAx] lt (monus N s) N ⋏ (gcd (monus N s) N ≐ one) :=
  let pos := Euler.pos_of_cop hN us
  .andI (Totatives.monus_lt pos hs) ((Totatives.gcd_reflect pos hs).eqTrans us)

/-- Multiplication respects reflection even if the product reduces to zero. -/
theorem rem_reflect_mul (v : PTm n) (hN : Γ ⊢[PRAAx] le two N) (hs : Γ ⊢[PRAAx] lt s N) :
    Γ ⊢[PRAAx] rem (monus N s * v) N ≐ rem (monus N (rem (s*v) N)) N := by
  have hr := Euler.rem_lt hN (s*v)
  refine Division.rem_eq_of_add_mul_eq (i := one + quo (s*v) N) (j := v) ?_
  ipra_lc -𝔞 v * natEq (eq_add_of_le (le_of_lt hs)) - natEq (div_mod_eq (s*v) N) +
    natEq (eq_add_of_le (le_of_lt hr))

/-- The second factor need not be reduced. Coprimality excludes a zero residue. -/
theorem product (hN : Γ ⊢[PRAAx] le two N) (hs : Γ ⊢[PRAAx] lt s N)
    (us : Γ ⊢[PRAAx] gcd s N ≐ one) (uv : Γ ⊢[PRAAx] gcd v N ≐ one) :
    Γ ⊢[PRAAx] rem (monus N s * v) N ≐ monus N (rem (s*v) N) := by
  have hr := Euler.rem_lt hN (s*v)
  have ur := Euler.cop_rem hN (Euler.cop_mul hN us uv)
  exact (rem_reflect_mul v hN hs).eqTrans (Totatives.sigma_pos hN (Euler.pos_of_cop hN ur) hr)

theorem inverse_row (hN : Γ ⊢[PRAAx] le two N) (uv : Γ ⊢[PRAAx] gcd v N ≐ one) :
    Γ ⊢[PRAAx] lt (inverseResidue v N) N ⋏ (gcd (inverseResidue v N) N ≐ one) ⋏
      (rem (inverseResidue v N * v) N ≐ one) :=
  .andI (Euler.rem_lt hN _) (.andI (Euler.cop_rem hN (PowerResidue.inv_cop hN uv))
    ((inverse_residue_mul v N (Common.pos_of_two_le hN) uv).eqTrans (Euler.rem_small hN hN)))

/-- An equality test after multiplication by s is a test for the unique preimage. -/
theorem test (hN : Γ ⊢[PRAAx] le two N) (us : Γ ⊢[PRAAx] gcd s N ≐ one)
    (hi : Γ ⊢[PRAAx] lt i N) (hv : Γ ⊢[PRAAx] lt v N)
    (hit : Γ ⊢[PRAAx] rem (s*v) N ≐ b) :
    Γ ⊢[PRAAx] eqb (rem (s*i) N) b ≐ eqb i v := by
  refine Permutation.eqb_swap (.impI (.impI ?_)) (.impI ?_)
  · exact .impE Prf.hyp1 ((rem_of_eq (congrMul (.eqRefl s) Prf.hyp0)).eqTrans hit.wk.wk)
  · exact (Euler.rem_small hN.wk hi.wk).eqSymm.eqTrans
      ((Gcd.rem_mul_cancel_of_coprime us.wk (Prf.hyp0.eqTrans hit.wk.eqSymm)).eqTrans
        (Euler.rem_small hN.wk hv.wk))

theorem inverse_tests (hN : Γ ⊢[PRAAx] le two N)
    (hv : Γ ⊢[PRAAx] lt v N) (uv : Γ ⊢[PRAAx] gcd v N ≐ one)
    (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] (eqb (rem (inverseResidue v N * i) N) one ≐ eqb i v) ⋏
      (eqb (rem (inverseResidue v N * i) N) (pred N) ≐ eqb i (monus N v)) := by
  have pair := (inverse_row hN uv).andE₂
  have hit : Γ ⊢[PRAAx] rem (inverseResidue v N * monus N v) N ≐ pred N :=
    ipra_chain [rem_of_eq (mul_comm _ _), product hN hv uv pair.andE₁,
      congrMonus (.eqRefl N) ((rem_of_eq (mul_comm _ _)).eqTrans pair.andE₂),
      monus_succ N zero, congrPred (monus_zero N)]
  exact .andI (test hN pair.andE₁ hi hv pair.andE₂)
    (test hN pair.andE₁ hi (reflected hN hv uv).andE₁ hit)

#print axioms reflected
#print axioms rem_reflect_mul
#print axioms product
#print axioms inverse_row
#print axioms test
#print axioms inverse_tests

end LeanProofs.IPRA.AnalyticNumberTheory.UnitReflection
