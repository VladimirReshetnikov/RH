import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameTransition

/-! # Explicit left and right factors relating two frame representatives -/

set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 9200

namespace LeanProofs.IPRA.Analysis.RationalSplitColumn

open_ipra
open RationalMatrixAlgebra
open RationalPositiveDefiniteInverse (ratInv subst_ratInv ratInv_mul_left ratInv_mul_right)
open RationalPrimeValuation (nonzero subst_nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant subst_determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {U V X Y A B W M q t : PTm n}

open RationalLocalSmith (nonzero_multiply_iff)
open RationalPrimeValuationOrder (nonzero_of_rationalEq)

theorem product_nonsingular (l : Γ ⊢[PRAAx] nonzero (determinant U q))
    (r : Γ ⊢[PRAAx] nonzero (determinant X q)) :
    Γ ⊢[PRAAx] nonzero (determinant (matMul U X q q q) q) :=
  nonzero_of_rationalEq ((nonzero_multiply_iff _ _).iffMpr (.andI l r)) (determinant_matMul U X q)

def rightFactor (U V X Y q : PTm n) :=
  transition (matMul U X q q q) (matMul V Y q q q) q

ipra_subst rightFactor [subst_transition,subst_matMul]

theorem transition_factor (Y : PTm n) (u : Γ ⊢[PRAAx] nonzero (determinant U q))
    (v : Γ ⊢[PRAAx] nonzero (determinant V q)) (x : Γ ⊢[PRAAx] nonzero (determinant X q)) :
    let L := transition V U q
    let R := rightFactor U V X Y q
    Γ ⊢[PRAAx] matEq (matMul (matMul L X q q q) R q q q) Y q q := by
  intro L R
  let D := ratInv V q
  refine matEq_trans (matMul_congr_left R q q q (matMul_assoc D U X q q q q)) ?_
  refine matEq_trans (matMul_assoc D _ R q q q q) ?_
  have e := transition_right (matMul V Y q q q) (product_nonsingular u x)
  refine matEq_trans (matMul_congr_right D q q q e) ?_
  exact matEq_trans (matEq_symm (matMul_assoc D V Y q q q q))
    (matEq_trans (matMul_congr_left Y q q q (ratInv_mul_left V q v)) (matMul_id_left Y q q))

theorem rightFactor_fixes (u : Γ ⊢[PRAAx] nonzero (determinant U q))
    (x : Γ ⊢[PRAAx] nonzero (determinant X q))
    (e : Γ ⊢[PRAAx] matEq (matMul U (matMul X A q q t) q q t)
      (matMul V (matMul Y A q q t) q q t) q t) :
    Γ ⊢[PRAAx] matEq (matMul (rightFactor U V X Y q) A q q t) A q t :=
  transition_fixes (product_nonsingular u x)
    (matEq_trans (matMul_assoc U X A q q q t) (matEq_trans e (matEq_symm (matMul_assoc V Y A q q q t))))

#print axioms transition_factor
#print axioms rightFactor_fixes

end LeanProofs.IPRA.Analysis.RationalSplitColumn
