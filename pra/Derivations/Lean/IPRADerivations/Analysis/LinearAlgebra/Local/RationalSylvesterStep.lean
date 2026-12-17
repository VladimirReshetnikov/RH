import IPRADerivations.Analysis.LinearAlgebra.Local.RationalValuationProduct

/-! # The two signs of a Sylvester equation under multiplication -/

set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.RationalMatrixValuation

open_ipra

open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalMatrixTraceAndProjectors (matSub subst_matSub matSub_congr_matEq matMul_sub_left
  matMul_sub_right)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {X Y Z m k p : PTm n} {s : ZT n}

/-- The sign depends on the order of the two complementary projections. -/
def signedDifference (X Y Z m k : PTm n) :=
  matEq X (matSub Y Z m k) m k ⋎ matEq X (matSub Z Y m k) m k

ipra_subst signedDifference [subst_matEq ,subst_matSub]

theorem bound_difference (hp : Γ ⊢[PRAAx] prime p)
    (eq : Γ ⊢[PRAAx] signedDifference X Y Z m k)
    (a : Γ ⊢[PRAAx] bound p Y m k s) (b : Γ ⊢[PRAAx] bound p Z m k s) :
    Γ ⊢[PRAAx] bound p X m k s := by
  unfold signedDifference at eq
  ipra_rcases eq as l | r with [hp,a,b]
  · exact of_equal hp l (difference hp a b)
  · exact of_equal hp r (difference hp b a)

theorem shift_left {U V W : PTm n}
    (eq : Γ ⊢[PRAAx] signedDifference X Y Z m k)
    (a : Γ ⊢[PRAAx] matEq (matMul U Y m m k) V m k)
    (b : Γ ⊢[PRAAx] matEq (matMul U Z m m k) W m k) :
    Γ ⊢[PRAAx] signedDifference (matMul U X m m k) V W m k := by
  unfold signedDifference at eq
  ipra_rcases eq as l | r with [a,b]
  · exact .orI₁ (matEq_trans (matMul_congr_right _ _ _ _ l)
      (matEq_trans (matMul_sub_right _ _ _ _ _ _) (matSub_congr_matEq a b)))
  · exact .orI₂ (matEq_trans (matMul_congr_right _ _ _ _ r)
      (matEq_trans (matMul_sub_right _ _ _ _ _ _) (matSub_congr_matEq b a)))

theorem shift_right {U V W : PTm n}
    (eq : Γ ⊢[PRAAx] signedDifference X Y Z m k)
    (a : Γ ⊢[PRAAx] matEq (matMul Y U m k k) V m k)
    (b : Γ ⊢[PRAAx] matEq (matMul Z U m k k) W m k) :
    Γ ⊢[PRAAx] signedDifference (matMul X U m k k) V W m k := by
  unfold signedDifference at eq
  ipra_rcases eq as l | r with [a,b]
  · exact .orI₁ (matEq_trans (matMul_congr_left _ _ _ _ l)
      (matEq_trans (matMul_sub_left _ _ _ _ _ _) (matSub_congr_matEq a b)))
  · exact .orI₂ (matEq_trans (matMul_congr_left _ _ _ _ r)
      (matEq_trans (matMul_sub_left _ _ _ _ _ _) (matSub_congr_matEq b a)))

#print axioms bound_difference
#print axioms shift_left
#print axioms shift_right

end LeanProofs.IPRA.Analysis.RationalMatrixValuation
