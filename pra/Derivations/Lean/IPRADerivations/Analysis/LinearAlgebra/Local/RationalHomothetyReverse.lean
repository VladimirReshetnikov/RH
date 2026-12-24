import IPRADerivations.Analysis.LinearAlgebra.Local.RationalHomothetyNorm
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLatticeComposition
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalUnitTest
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalZeroNorm

/-! # Reversing a lattice homothety

Apply the integral adjugate of L(X) to both lattices. Its value
on the algebra unit represents this same matrix under the regular
representation. Scaling that column by b gives the reverse multiplier. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open RationalCosetCode (sameLattice sameLattice_symm sameLattice_image sameLattice_left sameLattice_right)
open RationalDivision (rationalEq_refl)
open RationalGaugeMinimum (image_adjugate)
open RationalImageTransport (integer_scale)
open RationalIntegralAdjugate (adj integral)
open RationalIntegralBlocks (integerBasis integerRect integer_regular integer_mul)
open RationalMatrixAlgebra
open RationalMatrixScaling (scaleMat subst_scaleMat scaleMat_mul_left scaleMat_mul_right scaleMat_congr_matEq)
open RationalOrthogonalBasis (vecZero)
open RationalSignedInteger (natCode subst_natCode)
open RationalStarAlgebraTraceForm (isRatAlg regRep regRep_scale inRegAlg_scale inRegAlg_ratInv inRegAlg_regRep)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e d A B X b U V : PTm n}

def reverseMultiplier (E e d X b : PTm n) :=
  scaleMat (natCode b) (unitInverse E e d X) d one

ipra_subst reverseMultiplier [subst_scaleMat,subst_natCode,subst_unitInverse]

theorem unitInverse_regRep (alg : Γ ⊢[PRAAx] isRatAlg E e d)
    (nx : Γ ⊢[PRAAx] le one (norm E d X)) :
    Γ ⊢[PRAAx] matEq (adj (regRep E d X) d) (regRep E d (unitInverse E e d X)) d d :=
  inRegAlg_scale (natCode (norm E d X)) (inRegAlg_ratInv alg (inRegAlg_regRep E e d X alg) nx)

theorem homothety_reverse_span (alg : Γ ⊢[PRAAx] isRatAlg E e d)
    (base : Γ ⊢[PRAAx] integerBasis E d) (ix : Γ ⊢[PRAAx] integerRect X d one)
    (nx : Γ ⊢[PRAAx] le one (norm E d X))
    (span : Γ ⊢[PRAAx] sameLattice (multiplied E B d X) (scaleMat (natCode b) A d d) d U V) :
    Γ ⊢[PRAAx] sameLattice (multiplied E A d (reverseMultiplier E e d X b))
      (scaleMat (natCode (norm E d X)) B d d) d V U := by
  let J := adj (regRep E d X) d
  have h := sameLattice_image J (sameLattice_symm span)
  refine sameLattice_right (sameLattice_left h ?_) ?_
  · exact ipra_chain matEq_trans [
      scaleMat_mul_left (natCode b) J A d d d,
      matEq_symm (scaleMat_mul_right (natCode b) J A d d d),
      matMul_congr_left A d d d (scaleMat_congr_matEq (rationalEq_refl _) (unitInverse_regRep alg nx)),
      matMul_congr_left A d d d (matEq_symm (regRep_scale (natCode b) E d (unitInverse E e d X)))]
  exact ipra_chain matEq_trans [
    matMul_replace_left B d (RationalIntegralAdjugate.left (integer_regular base ix) nx),
    scaleMat_mul_right (natCode (norm E d X)) (identityMat d) B d d d,
    scaleMat_congr_matEq (rationalEq_refl _) (matMul_id_left B d d)]

theorem reverseMultiplier_spec (alg : Γ ⊢[PRAAx] isRatAlg E e d)
    (base : Γ ⊢[PRAAx] integerBasis E d)
    (ie : Γ ⊢[PRAAx] integerRect e d one) (ix : Γ ⊢[PRAAx] integerRect X d one)
    (hb : Γ ⊢[PRAAx] le one b) (nx : Γ ⊢[PRAAx] le one (norm E d X)) :
    Γ ⊢[PRAAx] integerRect (reverseMultiplier E e d X b) d one ⋏
      le one (norm E d (reverseMultiplier E e d X b)) := by
  have ir := integer_regular base ix
  have iy := integer_mul (integral ir nx) ie
  have prod : Γ ⊢[PRAAx] norm E d X * norm E d (unitInverse E e d X) ≐ pw (norm E d X) d :=
    ipra_chain [norm_product alg base ix iy,
      norm_scale (c := norm E d X) base ie (image_adjugate e ir nx),
      congrMul (.eqRefl _) (norm_unit alg base ie), Common.mul_one_right _]
  have ny := OrderTactics.one_le_of_mul_right (le_congr (.eqRefl _) prod.eqSymm (pw_one_le nx d))
  have eq := norm_scale (c := b) base iy (matEq_refl _ d one)
  exact .andI (integer_scale b iy)
    (le_congr (.eqRefl _) eq.eqSymm (Common.one_le_mul _ _ (pw_one_le hb d) ny))

theorem homothety_reverse (alg : Γ ⊢[PRAAx] isRatAlg E e d)
    (base : Γ ⊢[PRAAx] integerBasis E d)
    (ie : Γ ⊢[PRAAx] integerRect e d one) (ix : Γ ⊢[PRAAx] integerRect X d one)
    (hd : Γ ⊢[PRAAx] le one d) (hb : Γ ⊢[PRAAx] le one b)
    (nx : Γ ⊢[PRAAx] le one (norm E d X))
    (span : Γ ⊢[PRAAx] sameLattice (multiplied E B d X) (scaleMat (natCode b) A d d) d U V) :
    let Z := reverseMultiplier E e d X b
    Γ ⊢[PRAAx] integerRect Z d one ⋏ neg (vecZero Z d) ⋏
      sameLattice (multiplied E A d Z) (scaleMat (natCode (norm E d X)) B d d) d V U := by
  intro Z
  have h := reverseMultiplier_spec alg base ie ix hb nx
  have nz := OrderTactics.ne_zero_of_one_le h.andE₂
  exact .andI h.andE₁ (.andI (.impI (nz.wk.impE (norm_of_zero base.wk h.andE₁.wk hd.wk Prf.hyp0)))
    (homothety_reverse_span alg base ix nx span))

#print axioms subst_reverseMultiplier
#print axioms unitInverse_regRep
#print axioms homothety_reverse_span
#print axioms reverseMultiplier_spec
#print axioms homothety_reverse

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
