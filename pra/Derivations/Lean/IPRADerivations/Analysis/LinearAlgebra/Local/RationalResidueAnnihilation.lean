import IPRADerivations.Analysis.LinearAlgebra.Local.RationalReducedOrder
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalRegularValuation
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIntegralResidueLift

/-! # Annihilators in a reduced residue algebra

If a regular action kills a column modulo a prime, the same is
true for any multiple of that column. In a reduced algebra a
nonzero multiple cannot itself kill the original column. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 31000

namespace LeanProofs.IPRA.Analysis.RationalMatrixValuation

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalIntegralBlocks (integerBasis integerRect integer_regular integral_of_integer)
open RationalMatrixAlgebra
open RationalStarAlgebraTraceForm

variable {n : ℕ} {Γ : List (Fm PTm n)} {p E a h A B Z U T : PTm n}

theorem regular_commute (alg : Γ ⊢[PRAAx] isCommRatAlg E a h)
    (ra : Γ ⊢[PRAAx] inRegAlg E a h A) (rb : Γ ⊢[PRAAx] inRegAlg E a h B) :
    Γ ⊢[PRAAx] matEq (matMul A B h h h) (matMul B A h h h) h h :=
  ipra_chain matEq_trans [matEq_matMul ra rb,regRep_comm _ _ _ _ _ alg,
    matEq_symm (matEq_matMul rb ra)]

theorem annihilate_multiple (hp : Γ ⊢[PRAAx] prime p)
    (alg : Γ ⊢[PRAAx] isCommRatAlg E a h) (base : Γ ⊢[PRAAx] integerBasis E h)
    (ra : Γ ⊢[PRAAx] inRegAlg E a h A) (iu : Γ ⊢[PRAAx] integerRect U h one)
    (hit : Γ ⊢[PRAAx] bound p (matMul A Z h h one) h one (ZT.ofNat one)) :
    Γ ⊢[PRAAx] bound p (matMul (regRep E h (algMul E h Z U)) A h h h) h h (ZT.ofNat one) := by
  have rz := inRegAlg_regRep E a h Z alg.andE₁
  have r := inRegAlg_mul alg.andE₁ ra rz
  have cols := matMul_congr_right A h h one (algCoords_regRep E a h Z alg.andE₁)
  have z := regular_bound hp base r (of_equal hp (matEq_trans (matMul_assoc _ _ _ _ _ _ _) cols) hit)
  have c := regular_commute alg (inRegAlg_regRep E a h (algMul E h Z U) alg.andE₁) ra
  exact of_equal hp (ipra_chain matEq_trans [c,
      matMul_congr_right A h h h (regRep_algMul _ _ _ _ _ alg.andE₁),
      matEq_symm (matMul_assoc _ _ _ _ _ _ _)])
    (integral_right hp z (integral_of_integer hp (integer_regular base iu)))

theorem reduced_column (hp : Γ ⊢[PRAAx] prime p)
    (alg : Γ ⊢[PRAAx] isCommRatAlg E a h) (base : Γ ⊢[PRAAx] integerBasis E h)
    (ia : Γ ⊢[PRAAx] integerRect a h one) (red : Γ ⊢[PRAAx] reducedAt p E h)
    (it : Γ ⊢[PRAAx] integerRect T h one)
    (sq : Γ ⊢[PRAAx] bound p (matMul (regRep E h T) (regRep E h T) h h h) h h (ZT.ofNat one)) :
    Γ ⊢[PRAAx] bound p T h one (ZT.ofNat one) := by
  have z := reduced_apply red (integral_of_integer hp (integer_regular base it)) sq
  exact of_equal hp (matEq_symm (algCoords_regRep E a h T alg.andE₁))
    (integral_right hp z (integral_of_integer hp ia))

#print axioms regular_commute
#print axioms annihilate_multiple
#print axioms reduced_column

end LeanProofs.IPRA.Analysis.RationalMatrixValuation
