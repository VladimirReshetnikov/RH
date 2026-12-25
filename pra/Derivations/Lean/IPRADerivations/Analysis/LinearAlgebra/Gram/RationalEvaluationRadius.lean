import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalRowBound
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalGaussianEvaluation
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianL1

/-! # Bounding a Gaussian evaluation on a standard column -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1200000

namespace LeanProofs.IPRA.Analysis.RationalRowEvaluation

open_ipra
open LeanProofs.IPRA.IntOrder (zabs_congr)
open ComplexLogarithmRemainder (eval_re_code eval_im_code)
open GaussianL1 (norm1)
open GaussianPolynomialDeterminantTerms (cell)
open RationalArgmin (rationalEq rationalEq_congr)
open RationalEmbeddedLength (entries entries_at)
open RationalIntegralBlocks (integerRect)
open RationalMatrixAlgebra (matEq_at matEq_symm)
open RationalNegacyclic (integer_standard)
open RationalRepresentationOrder (represents_of_rationalEq)
open RationalStarAlgebraTraceForm (stdCol matMul_stdCol colOfMat_at)

variable {n : ℕ} {Γ : List (Fm PTm n)} {U V d A j : PTm n}

theorem standard_dot (R : PTm n) (hj : Γ ⊢[PRAAx] lt j d) :
    Γ ⊢[PRAAx] rationalEq (cell R zero j) (dot R d (stdCol d j)) :=
  rationalEq_congr (colOfMat_at R j one zero (le_refl one)) (.eqRefl _)
    (matEq_at (matEq_symm (matMul_stdCol R one d j hj)) (le_refl one) (le_refl one))

theorem norm_standard (iu : Γ ⊢[PRAAx] integerRect U one d)
    (iv : Γ ⊢[PRAAx] integerRect V one d)
    (u : Γ ⊢[PRAAx] entries U one d A) (v : Γ ⊢[PRAAx] entries V one d A)
    (hj : Γ ⊢[PRAAx] lt j d) :
    Γ ⊢[PRAAx] le (norm1 (evaluate U V d (stdCol d j))) (two*A) := by
  have ij := integer_standard hj
  have r := represents_of_rationalEq (standard_dot U hj) (represents_dot iu ij)
  have s := represents_of_rationalEq (standard_dot V hj) (represents_dot iv ij)
  let a := value U d (stdCol d j)
  let b := value V d (stdCol d j)
  refine le_congr (congrAdd (zabs_congr (eval_re_code a b)).eqSymm
    (zabs_congr (eval_im_code a b)).eqSymm) ?_ (Common.add_le_add
      ((radius r A).iffMp (entries_at u (le_refl one) hj))
      ((radius s A).iffMp (entries_at v (le_refl one) hj)))
  ipra_ring

#print axioms standard_dot
#print axioms norm_standard

end LeanProofs.IPRA.Analysis.RationalRowEvaluation
