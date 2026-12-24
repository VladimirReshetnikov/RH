import IPRADerivations.Analysis.LinearAlgebra.Local.RationalEigenSum
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIntegralProduct

/-! # Integer powers and finite sums of rational matrices

Check each denominator at the finitely many primes in the rectangular
integrality test. The local closure laws then apply at every such prime. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.Analysis.RationalIntegralBlocks

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open RationalCyclicAction (power subst_power power_integral)
open RationalGreedySubspaceSelection (matSum subst_matSum)
open RationalMatrixAlgebra (subst_integralRect)
open RationalMatrixValuation (integral_matSum)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem integer_power (k : PTm n) {T m : PTm n} (ht : Γ ⊢[PRAAx] integerRect T m m) :
    Γ ⊢[PRAAx] integerRect (power T m k) m m := by
  apply integer_of_rectTests
  ipra_enter [_bound,hp] with [ht] using
    [rectTests,subst_power,subst_prime,subst_integralRect,subst_integerRect]
  exact power_integral _ _ _ _ hp (integral_of_integer hp ht)

private theorem local_rows (F : PTm 2) (N y m : PTm n) {p : PTm n}
    (hp : Γ ⊢[PRAAx] prime p)
    (row : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      integerRect (inst2 F (var 0) (Syn.shift y)) (Syn.shift m) (Syn.shift m))) :
    Γ ⊢[PRAAx] RationalMatrixAlgebra.integralRect p (matSum F N y m) m m := by
  refine integral_matSum F N y m hp ?_
  ipra_enter [hi] with [hp] using [subst_prime,subst_inst2,subst_integralRect]
  exact integral_of_integer hp (row.allOpen.wk.impE hi)

theorem integer_matSum (F : PTm 2) (N y m : PTm n)
    (row : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      integerRect (inst2 F (var 0) (Syn.shift y)) (Syn.shift m) (Syn.shift m))) :
    Γ ⊢[PRAAx] integerRect (matSum F N y m) m m := by
  apply integer_of_rectTests
  ipra_enter [_bound,hp] with [row] using [rectTests,subst_matSum,subst_prime,subst_integralRect,
    subst_integerRect,subst_inst2,Syn.subst_up_shift,InductTactics.subst_up_shift_raw]
  exact local_rows F _ _ _ hp row

#print axioms integer_power
#print axioms integer_matSum

end LeanProofs.IPRA.Analysis.RationalIntegralBlocks
