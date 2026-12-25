import IPRADerivations.Algebra.FiniteSeries.ScalarPowerReading
import IPRADerivations.Algebra.FiniteSeries.StandardMonic
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.PowerRelation

/-! # Reading a Ramanujan relation at a primitive scalar root

Use a degree-one monic algebra at precision one. Only the natural
sum and the original modulus appear in the conclusion. -/

set_option autoImplicit false
set_option maxHeartbeats 165000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open scoped LeanProofs.IPRA.Algebra.FiniteSeries.StandardMonic
open ModularArithmetic (primitivePeriod)

variable {n : ℕ} {Γ : List (Fm PTm n)}
  {p D j k W y : PTm n} {r : PTm 2}

theorem primitive_power_relation (hp : Γ ⊢[PRAAx] Primes.prime p)
    (nd : Γ ⊢[PRAAx] neg (dvd p D)) (hD : Γ ⊢[PRAAx] le one D)
    (hj : Γ ⊢[PRAAx] lt j D) (hk : Γ ⊢[PRAAx] le k D)
    (root : Γ ⊢[PRAAx] primitivePeriod p W D)
    (rel : Γ ⊢[PRAAx] reproduces r p D j k y) :
    Γ ⊢[PRAAx] rem (ap2 (sumF (scalarTerms r)) k (pairT W y)) p ≐ rem (pw W j) p := by
  have hq := le_trans hp.andE₁ (le_base_pw (le_refl one))
  have hR : Γ ⊢[PRAAx] lt zero (pw (pw p one) one) :=
    pw_one_le (le_trans Common.one_le_two hq) one
  have sep := scalar_separated_powers zero hp (le_refl one) hR root
  have rel' : Γ ⊢[PRAAx] reproduces r (pw p one) D j k y := by
    ipra_rw [Common.pw_one p] using [subst_reproduces]
    exact rel
  have eq := power_relation hp (le_refl one) nd (le_refl one) hR hD hj hk sep rel'
  have read := scalar_relation_rem r W k y j hq (le_refl one) hR eq
  exact (congrAp2 remF (.eqRefl _) (Common.pw_one p).eqSymm).eqTrans
    (read.eqTrans (congrAp2 remF (.eqRefl _) (Common.pw_one p)))

#print axioms primitive_power_relation

end LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan
