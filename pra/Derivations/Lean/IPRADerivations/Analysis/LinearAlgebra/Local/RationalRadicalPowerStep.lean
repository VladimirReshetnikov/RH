import IPRADerivations.Analysis.LinearAlgebra.Local.RationalRadicalStep
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCyclicPowers
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixQuotient

/-! # Removing one radical factor from a power

For Z = T^i Y^j, the hypotheses give integrality of TZ and of
T^(i+1) Y^(2j). Multiplying the latter by T^i gives (TZ)Z, so
the radical criterion applies to Z. -/

set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.RationalMatrixValuation

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalBlockRank (regular_comm)
open RationalCyclicAction (power power_succ power_integral power_add)
open RationalMatrixAlgebra
open RationalStarAlgebraTraceForm (isCommRatAlg inRegAlg inRegAlg_mul)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p E a m T Y : PTm n}

theorem radical_power_step {i j : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (s : Γ ⊢[PRAAx] isCommRatAlg E a m) (r : Γ ⊢[PRAAx] radicalAt p E a T m)
    (t : Γ ⊢[PRAAx] inRegAlg E a m T) (it : Γ ⊢[PRAAx] integralRect p T m m)
    (reg : Γ ⊢[PRAAx] inRegAlg E a m Y)
    (u : Γ ⊢[PRAAx] integralRect p (matMul (power T m (succ i)) (power Y m j) m m m) m m)
    (v : Γ ⊢[PRAAx] integralRect p (matMul (power T m (succ i)) (power Y m (j+j)) m m m) m m) :
    Γ ⊢[PRAAx] integralRect p (matMul (power T m i) (power Y m j) m m m) m m := by
  ipra_rw [power_succ] at u using [subst_integralRect,subst_matMul]
  ipra_rw [power_succ] at v using [subst_integralRect,subst_matMul]
  have ti := regular_power i s.andE₁ t
  have z := inRegAlg_mul s.andE₁ ti (regular_power j s.andE₁ reg)
  refine integral_of_bound hp (wellFormedRect_matMul _ _ _ _ _) (radical_apply r z ?_ ?_)
  · exact integralRect_congr_matEq _ _ _ _ _ hp (wellFormedRect_matMul _ _ _ _ _)
      (matEq_symm (matMul_assoc _ _ _ _ _ _ _)) u
  · refine integralRect_congr_matEq _ _ _ _ _ hp (wellFormedRect_matMul _ _ _ _ _) ?_
      (integralRect_matMul _ _ _ _ _ _ hp (power_integral _ _ _ i hp it) v)
    ipra_mat_mul [regular_comm s (inRegAlg_mul s.andE₁ t z) ti, power_add Y m j j]

#print axioms radical_power_step

end LeanProofs.IPRA.Analysis.RationalMatrixValuation
