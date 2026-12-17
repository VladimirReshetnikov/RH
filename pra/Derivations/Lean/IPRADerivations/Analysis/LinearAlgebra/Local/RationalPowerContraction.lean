import IPRADerivations.Analysis.LinearAlgebra.Local.RationalSylvesterContraction
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalSylvesterPowers

/-! # A Sylvester contraction for nilpotent reductions -/

set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.RationalMatrixValuation

open_ipra

open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalBlockTriangular (zeroMat)
open RationalCyclicAction (power subst_power)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {A B X m k p e f : PTm n}

/-- A fixed exponent witnesses nilpotence of the reduction. -/
def nilpotentAt (p A m e : PTm n) :=
  integralRect p A m m ⋏ bound p (power A m e) m m (ZT.ofNat one)

ipra_subst nilpotentAt [subst_integralRect,subst_power,subst_bound]

/-- If the two operators are nilpotent modulo p, the difference of
their actions cannot fix or negate any nonzero rational matrix. -/
theorem power_contraction (hp : Γ ⊢[PRAAx] prime p)
    (a : Γ ⊢[PRAAx] nilpotentAt p A m e) (b : Γ ⊢[PRAAx] nilpotentAt p B k f)
    (eq : Γ ⊢[PRAAx] signedDifference X (matMul A X m m k) (matMul X B m k k) m k) :
    Γ ⊢[PRAAx] matEq X (zeroMat m k) m k := by
  apply zero_of_gain (p := p)
  refine .impI ?_
  exact (descend_powers f hp.wk a.andE₁.wk b.andE₁.wk eq.wk
    (swap_bounds (product hp.wk a.andE₂.wk .hyp0))).impE (product hp.wk .hyp0 b.andE₂.wk)

#print axioms power_contraction

end LeanProofs.IPRA.Analysis.RationalMatrixValuation
