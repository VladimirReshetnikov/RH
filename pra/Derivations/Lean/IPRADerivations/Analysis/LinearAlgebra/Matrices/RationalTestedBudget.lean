import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCyclicSpanning

/-! # Local clearing budgets from integral test values

When the translated input factors through a test matrix `F`, it suffices
to check integrality of `F W`. A test of full column rank also supplies
the factorization via its computed rational left inverse. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalLocalClearing

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open RationalMatrixAlgebra
open RationalFullRankSolver (fullColumns leftInverse left_inverse)
open RationalLocalOptimalCarry (clearCost_congr_matEq)
open RationalGreedySubspaceSelection (greedy199Param subst_greedy199Param translateBlockBody
  inst2_translateBlockBody)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem localBudget_congr {U : PTm 2} {p R G X Y L N m k y β : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (eq : Γ ⊢[PRAAx] matEq X Y m k)
    (cost : Γ ⊢[PRAAx] localBudget (translateBlockBody U) p R L N m k
      (greedy199Param G zero X m k y) β) :
    Γ ⊢[PRAAx] localBudget (translateBlockBody U) p R L N m k
      (greedy199Param G zero Y m k y) β := by
  unfold localBudget
  ipra_enter [hg] with [hp,eq,cost] using [subst_prime,subst_matEq,subst_localBudget,
    subst_clearCost,subst_matMul,subst_greedy199Param,subst_inst2]
  ipra_scope g sh Δ shifting [p,R,L,m,k,y]
  have h := local_at cost hg
  ipra_rw [inst2_translateBlockBody] at h using [subst_clearCost,subst_matMul]
  ipra_rw [inst2_translateBlockBody] using [subst_clearCost,subst_matMul]
  have e := matMul_congr_right R' L' m' k'
    (matMul_congr_right (inst2 U g y') m' m' k' eq)
  exact le_congr (clearCost_congr_matEq p' _ _ L' k' hp e) (.eqRefl _) h

theorem localBudget_factor {U : PTm 2} {p R G X Z W F L N m s b k y β : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (fac : Γ ⊢[PRAAx] matEq X (matMul Z F m b s) m s)
    (int : Γ ⊢[PRAAx] integralRect p (matMul F W b s k) b k)
    (cost : Γ ⊢[PRAAx] localBudget (translateBlockBody U) p R L N m b
      (greedy199Param G zero Z m b y) β) :
    Γ ⊢[PRAAx] localBudget (translateBlockBody U) p R L N m k
      (greedy199Param G zero (matMul X W m s k) m k y) β :=
  localBudget_congr hp
    (matEq_symm (matEq_trans (matMul_congr_left W m s k fac) (matMul_assoc Z F W m b s k)))
    (localBudget_right_mul hp int cost)

theorem localBudget_test {U : PTm 2} {p R G X W F L N m s b k y β : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (test : Γ ⊢[PRAAx] fullColumns F b s)
    (int : Γ ⊢[PRAAx] integralRect p (matMul F W b s k) b k)
    (cost : Γ ⊢[PRAAx] localBudget (translateBlockBody U) p R L N m b
      (greedy199Param G zero (matMul X (leftInverse F b s) m s b) m b y) β) :
    Γ ⊢[PRAAx] localBudget (translateBlockBody U) p R L N m k
      (greedy199Param G zero (matMul X W m s k) m k y) β := by
  refine localBudget_factor hp (matEq_symm ?_) int cost
  exact matEq_trans (matMul_assoc X _ F m s b s)
    (matEq_trans (matMul_congr_right X m s s (left_inverse F b s test)) (matMul_id_right X m s))

#print axioms localBudget_congr
#print axioms localBudget_factor
#print axioms localBudget_test

end LeanProofs.IPRA.Analysis.RationalLocalClearing
