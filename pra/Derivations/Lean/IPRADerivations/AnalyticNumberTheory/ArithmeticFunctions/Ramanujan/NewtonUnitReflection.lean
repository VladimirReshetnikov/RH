import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.NewtonCorrectionParity
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.UnitReflection
import IPRADerivations.Core.RewriteTactics

/-! # Reflected unit rows and the two corrections in an inverse row -/

set_option autoImplicit false
set_option maxHeartbeats 780000

namespace LeanProofs.IPRA.AnalyticNumberTheory.NewtonUnitMatrix

open_ipra
open LeanProofs.IPRA.Combinatorics.BinomialLinear (sign)
open LeanProofs.IPRA.Combinatorics.NewtonBernoulli (beta)
open ModularArithmetic (inverseResidue)

variable {n : ℕ} {Γ : List (Fm PTm n)} {N s v i : PTm n}

theorem reflected_difference (e : PTm n) (hN : Γ ⊢[PRAAx] le two N)
    (hs : Γ ⊢[PRAAx] lt s N) (us : Γ ⊢[PRAAx] gcd s N ≐ one)
    (uv : Γ ⊢[PRAAx] gcd v N ≐ one) :
    Γ ⊢[PRAAx] ZT.eq
      (g N e (rem (s*v) N) - sign e * g N e (rem (monus N s * v) N))
      (ZT.ofNat two * beta N (succ e) (rem (s*v) N)) := by
  ipra_rw [UnitReflection.product hN hs us uv] using [subst_g,ZT.subst_eq,ZT.subst_sub,ZT.subst_mul]
  exact g_sub_reflect e (le_trans Common.one_le_two hN) (le_of_lt (Euler.rem_lt hN _))

theorem inverse_correction (e : PTm n) (hN : Γ ⊢[PRAAx] le two N)
    (hv : Γ ⊢[PRAAx] lt v N) (uv : Γ ⊢[PRAAx] gcd v N ≐ one)
    (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] ZT.eq (correction N e (rem (inverseResidue v N * i) N))
      (sign e * ZT.ofNat (eqb i v) + ZT.ofNat (eqb i (monus N v))) := by
  have h := UnitReflection.inverse_tests hN hv uv hi
  ipra_lc ZT.toZ_eq (correction_eq (Γ := Γ) N e (rem (inverseResidue v N * i) N)) +
    ZT.toZ Γ (sign e) * natEq h.andE₁ + natEq h.andE₂

#print axioms reflected_difference
#print axioms inverse_correction

end LeanProofs.IPRA.AnalyticNumberTheory.NewtonUnitMatrix
