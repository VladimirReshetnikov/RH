import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCyclicPool
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTestedBudget
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCyclicGauge
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTranslatedBudget

/-! # A single cost test before the cyclic differences and translations

Use the local test F as coordinates for the source. If each generator
is integral in these coordinates then the whole product of differences
preserves integrality there. Left translations with integral actions
on the measured space preserve the same clearing bound. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalCyclicAction

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalMatrixAlgebra
open RationalFullRankSolver (fullColumns leftInverse left_inverse)
open RationalGreedySubspaceSelection (translateBlockBody greedy199Param)
open RationalLocalClearing (clearCost localBudget localBudget_factor integralTranslates
  localBudget_intertwine)

variable {n : ℕ} {Γ : List (Fm PTm n)} {U D : PTm 2}
  {p P Z T G R F f L m s N y z β : PTm n}

/-- The original projected map in the local source coordinates. -/
def localMap (P Z F m s : PTm n) := matMul (matMul P Z m m s) (leftInverse F s s) m s s

ipra_subst localMap [subst_matMul,RationalFullRankSolver.subst_leftInverse]

theorem factor_candidates (P Z T f : PTm n) (rank : Γ ⊢[PRAAx] fullColumns F s s) :
    Γ ⊢[PRAAx] matEq (candidates P Z T m s f)
      (matMul (localMap P Z F m s) (matMul F (product T s f) s s s) m s s) m s := by
  let A := matMul P Z m m s
  let V := product T s f
  let I := leftInverse F s s
  have inv := matEq_trans (matEq_symm (matMul_assoc (Γ := Γ) I F V s s s s))
    (matEq_trans (matMul_congr_left V s s s (left_inverse _ _ _ rank)) (matMul_id_left V s s))
  exact matEq_trans (matEq_symm (matMul_assoc P Z V m m s s))
    (matEq_symm (matEq_trans (matMul_assoc A I _ m s s s) (matMul_congr_right A m s s inv)))

theorem budget_before_differences (hp : Γ ⊢[PRAAx] prime p)
    (rank : Γ ⊢[PRAAx] fullColumns F s s)
    (act : Γ ⊢[PRAAx] integralGauges p F T s f)
    (cost : Γ ⊢[PRAAx] localBudget (translateBlockBody U) p R L N m s
      (greedy199Param G zero (localMap P Z F m s) m s y) β) :
    Γ ⊢[PRAAx] localBudget (translateBlockBody U) p R L N m s
      (greedy199Param G zero (matMul (candidates P Z T m s f) (leftInverse F s s) m s s) m s y) β :=
  localBudget_factor hp (factor_candidates P Z T f rank) (gauge_product hp rank act) cost

theorem budget_before_translations (hp : Γ ⊢[PRAAx] prime p)
    (rank : Γ ⊢[PRAAx] fullColumns F s s)
    (act : Γ ⊢[PRAAx] integralGauges p F T s f)
    (tr : Γ ⊢[PRAAx] integralTranslates U D p R L m N y z)
    (cost : Γ ⊢[PRAAx] le (clearCost p (matMul R (localMap P Z F m s) L m s) L s) β) :
    Γ ⊢[PRAAx] localBudget (translateBlockBody U) p R L N m s
      (greedy199Param G zero (matMul (candidates P Z T m s f) (leftInverse F s s) m s s) m s y) β :=
  budget_before_differences hp rank act (localBudget_intertwine hp tr cost)

#print axioms factor_candidates
#print axioms budget_before_differences
#print axioms budget_before_translations

end LeanProofs.IPRA.Analysis.RationalCyclicAction
