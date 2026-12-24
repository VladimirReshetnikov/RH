import IPRADerivations.Algebra.IntegerPowerTaylor
import IPRADerivations.Combinatorics.NewtonBernoulliPrefix

/-! # Pairing an arithmetic progression with its reflection

The terms at i and m−1−i in the progressions starting at a and N−a
sum to mN. Thus the Taylor step is independent of i. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Combinatorics.NewtonBernoulli

open_ipra
open LeanProofs.IPRA.Algebra.IntegerPowerTaylor (tail subst_tail reflected_of_sum)
open BinomialLinear (sign)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def reflectionTail (N k a m i : PTm n) :=
  tail (a+i*N) (monus N a + monus m (succ i)*N) k

ipra_subst reflectionTail [subst_tail]

theorem reflection_term (k : PTm n) {N a m i : PTm n}
    (ha : Γ ⊢[PRAAx] le a N) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] ZT.eq (ZT.ofNat (pw (monus N a + monus m (succ i)*N) (succ k)))
      (sign (succ k) * ZT.ofNat (pw (a+i*N) (succ k)) +
        sign k * ZT.ofNat (succ k * (m*N) * pw (a+i*N) k) +
        ZT.ofNat ((m*N)*(m*N)) * reflectionTail N k a m i) := by
  have sum : Γ ⊢[PRAAx] (a+i*N) + (monus N a + monus m (succ i)*N) ≐ m*N := by
    ipra_lc -natEq (eq_add_of_le ha) - 𝔞 N * natEq (eq_add_of_le hi)
  exact reflected_of_sum k sum

#print axioms subst_reflectionTail
#print axioms reflection_term

end LeanProofs.IPRA.Combinatorics.NewtonBernoulli
