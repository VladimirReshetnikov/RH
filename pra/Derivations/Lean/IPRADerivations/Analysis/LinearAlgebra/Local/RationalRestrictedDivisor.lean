import IPRADerivations.Analysis.LinearAlgebra.Local.RationalGraphDivisor
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalRestrictedColumns
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalSaturatedRestriction

/-! # A single integer for all local restriction costs

Apply the graph divisor to the restriction in an integral basis of
the saturated span. Integral coordinates in that basis and in the
local row basis give the two inequalities at each prime. -/

set_option autoImplicit false
set_option maxHeartbeats 720000

namespace LeanProofs.IPRA.Analysis.RationalLocalClearing

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (val)
open RationalFullRankSolver (fullColumns leftInverse left_inverse)
open RationalGraphColumns (divisor subst_divisor divisor_pos divisor_val)
open RationalIndependentColumns (right_of_equal_width)
open RationalIntegralBlocks (integral_of_integer)
open RationalLocalLattice (rowBasis rowBasisSpan rowBasisSpan_integral rowBasis_span_eq
  row_basis_full width_le)
open RationalLocalOptimalCarry (clearCost_congr_matEq)
open RationalMatrixAlgebra
open RationalPositiveDefiniteInverse (ratInv ratInv_mul_right)
open RationalSaturation (basis reader subst_basis saturated)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p F b d : PTm n}

def restrictedDivisor (P F m b d : PTm n) := divisor (matMul P (basis F b d) m b d) m d

ipra_subst restrictedDivisor [subst_divisor,subst_matMul,subst_basis]

theorem restrictedDivisor_pos (P F m b d : PTm n) :
    Γ ⊢[PRAAx] le one (restrictedDivisor P F m b d) :=
  divisor_pos _ _ _

private theorem recover {J A S : PTm n}
    (span : Γ ⊢[PRAAx] matEq F (matMul S A b d d) b d)
    (inv : Γ ⊢[PRAAx] matEq (matMul A J d d d) (identityMat d) d d) :
    Γ ⊢[PRAAx] matEq (matMul F J b d d) S b d :=
  matEq_trans (matMul_congr_left J b d d span) (matEq_trans (matMul_assoc S A J b d d d)
    (matEq_trans (matMul_congr_right S b d d inv) (matMul_id_right S b d)))

theorem restrictedDivisor_val (P m : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hf : Γ ⊢[PRAAx] fullColumns F b d) :
    Γ ⊢[PRAAx] val p (restrictedDivisor P F m b d) ≐ restrictionCost p P F m b d := by
  let K := basis F b d
  let D := reader F b d
  let S := rowBasisSpan p F b d
  let A := rowBasis p F b d
  have wd := width_le hf
  have left := left_inverse F b d hf
  ipra_rcases saturated left as ⟨ik,id,_,span,nz⟩
  have globalSpan := recover (matEq_symm span) (ratInv_mul_right _ _ nz)
  refine (divisor_val _ _ _ hp).eqTrans (le_antisymm
    (cost_of_columns P m hp wd globalSpan (integral_of_integer hp ik)) ?_)
  have localSpan := recover (rowBasis_span_eq p F b d hp wd)
    (right_of_equal_width (.eqRefl _) (left_inverse A d d (row_basis_full hp hf)))
  have back := RationalSaturation.span_coordinates left localSpan
  have coord := integralRect_matMul p D S d b d hp (integral_of_integer hp id)
    (rowBasisSpan_integral p F b d hp wd)
  have eq := matEq_trans (matMul_assoc P K (matMul D S d b d) m b d d)
    (matMul_congr_right P m b d back)
  exact le_congr (clearCost_congr_matEq _ _ _ _ _ hp eq) (.eqRefl _)
    (cost_integral_right p (matMul P K m b d) _ m d d hp coord)

#print axioms restrictedDivisor_pos
#print axioms restrictedDivisor_val

end LeanProofs.IPRA.Analysis.RationalLocalClearing
