import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPrimeOrbitPrefix
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceCyclotomicSum
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceConductorFactor

/-! # Both generator tests for a cyclotomic order of prime-power conductor -/

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Foundations.NumeralPrimes (num_le)
open RationalBlockTriangular (zeroMat)
open RationalCyclicAction (power subst_power orbitSum subst_orbitSum)
open RationalIntegralBlocks (integerBasis_at integral_of_integer)
open RationalMatrixAlgebra
open RationalMatrixValuation (bound subst_bound frobeniusAt bound_of_orbit prime_frobenius)
open RationalPascal (row checked_frobenius)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p h s U : PTm n}

theorem stride_bound {e : PTm n} (stride : Γ ⊢[PRAAx] s ≐ pw p e)
    (hp : Γ ⊢[PRAAx] prime p) (f : Γ ⊢[PRAAx] frobeniusAt p h)
    (u : Γ ⊢[PRAAx] integralRect p U h h)
    (sum : Γ ⊢[PRAAx] matEq (orbitSum (power U h s) h p) (zeroMat h h) h h) :
    Γ ⊢[PRAAx] bound p (power (RationalCyclicAction.difference U h) h (p*s)) h h (ZT.ofNat one) := by
  ipra_rw [stride] at sum using [subst_matEq,subst_orbitSum,subst_power]
  ipra_rw [stride] using [subst_bound,subst_power]
  exact bound_of_orbit e hp f u sum

namespace TraceOrder

variable {m e : PTm n}

theorem cycles_of_frobenius (hp : Γ ⊢[PRAAx] prime p)
    (hm : Γ ⊢[PRAAx] le two m) (size : Γ ⊢[PRAAx] p ≐ succ m)
    (stride : Γ ⊢[PRAAx] s ≐ pw p e)
    (f : Γ ⊢[PRAAx] frobeniusAt p (m*s)) :
    Γ ⊢[PRAAx] (cyclotomic p m s).cycleTests p s := by
  have hs := le_congr (.eqRefl _) stride.eqSymm (pw_one_le (le_trans Common.one_le_two hp.andE₁) e)
  have hh := degree_bound hm hs
  have dim := mul_comm (Γ := Γ) m s
  have sum := cyclotomic_sum hs dim hh
  ipra_rw [← size] at sum using [subst_matEq,subst_orbitSum]
  have iu := integral_of_integer hp (integerBasis_at (RationalCyclotomic.integer_basis hs dim) hh)
  exact .andI sum (stride_bound stride hp f iu sum)

theorem prime_cycles (hp : Γ ⊢[PRAAx] prime p)
    (hm : Γ ⊢[PRAAx] le two m) (size : Γ ⊢[PRAAx] p ≐ succ m)
    (stride : Γ ⊢[PRAAx] s ≐ pw p e) :
    Γ ⊢[PRAAx] (cyclotomic p m s).cycleTests p s :=
  cycles_of_frobenius hp hm size stride (prime_frobenius _ hp)

/-- Specialization for callers with a checked Pascal row. -/
theorem cyclotomic_cycles {k : ℕ} (hk : 2 ≤ k)
    (hp : Γ ⊢[PRAAx] prime (num (k+1))) {e : PTm n}
    (stride : Γ ⊢[PRAAx] s ≐ pw (num (k+1)) e)
    (check : row (k+1) k = List.replicate (k+1) 1) :
    Γ ⊢[PRAAx] (cyclotomic (num (k+1)) (num k) s).cycleTests (num (k+1)) s :=
  cycles_of_frobenius hp (num_le hk) (.eqRefl _) stride (checked_frobenius _ hp check)

#print axioms cycles_of_frobenius
#print axioms prime_cycles
#print axioms cyclotomic_cycles

end TraceOrder
end LeanProofs.IPRA.Analysis.RationalMetricGraph
