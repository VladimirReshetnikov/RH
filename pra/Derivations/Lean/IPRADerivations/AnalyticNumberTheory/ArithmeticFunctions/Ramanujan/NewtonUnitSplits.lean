import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.NewtonUnitReflection

/-! # Row identities for the two Newton kernel tests

Both identities use addition and the same signed multiplier. The second
identity keeps the two indicator functions on different sides, including
when v and N−v coincide. -/

set_option autoImplicit false
set_option maxHeartbeats 740000

namespace LeanProofs.IPRA.AnalyticNumberTheory.NewtonUnitMatrix

open_ipra
open LeanProofs.IPRA.Combinatorics.BinomialLinear (sign sign_succ)
open LeanProofs.IPRA.Combinatorics.NewtonBernoulli (beta)
open ModularArithmetic (inverseResidue)

variable {n : ℕ} {Γ : List (Fm PTm n)} {N s v i : PTm n}

theorem reflected_sum (e : PTm n) (hN : Γ ⊢[PRAAx] le two N)
    (hs : Γ ⊢[PRAAx] lt s N) (us : Γ ⊢[PRAAx] gcd s N ≐ one)
    (uv : Γ ⊢[PRAAx] gcd v N ≐ one) :
    Γ ⊢[PRAAx] ZT.eq
      (g N e (rem (s*v) N) + sign (succ e) * g N e (rem (monus N s * v) N))
      (ZT.ofNat two * beta N (succ e) (rem (s*v) N)) := by
  ipra_zlc reflected_difference e hN hs us uv +
    ZT.toZ Γ (g N e (rem (monus N s * v) N)) * sign_succ (Γ := Γ) e

theorem inverse_split (e : PTm n) (hN : Γ ⊢[PRAAx] le two N)
    (hv : Γ ⊢[PRAAx] lt v N) (uv : Γ ⊢[PRAAx] gcd v N ≐ one)
    (hi : Γ ⊢[PRAAx] lt i N) :
    let a := rem (inverseResidue v N * i) N
    Γ ⊢[PRAAx] ZT.eq (g N e a + sign (succ e) * ZT.ofNat (eqb i v))
      (beta N (succ e) a + ZT.ofNat (eqb i (monus N v))) := by
  intro a
  ipra_zlc [g,a] inverse_correction e hN hv uv hi + 𝔞 (eqb i v) * sign_succ (Γ := Γ) e

#print axioms reflected_sum
#print axioms inverse_split

end LeanProofs.IPRA.AnalyticNumberTheory.NewtonUnitMatrix
