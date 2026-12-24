import IPRADerivations.Analysis.LinearAlgebra.Local.RationalGaugeStep
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalHomothetyNorm
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLatticeComposition
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalRepresentationTransfer

/-! # The identity homothety and nonzero multipliers -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open RationalBlockAlgebraDeterminant (isRatField)
open RationalCosetCode (sameLattice sameLattice_refl sameLattice_left sameLattice_right)
open RationalDivision (rationalEq_symm rationalEq_trans)
open RationalGaugeMinimum (zero_reflect)
open RationalMatrixAlgebra (identityMat matEq_symm matEq_trans matMul_congr_left matMul_id_left
  determinant_congr_matEq)
open RationalMatrixScaling (scaleMat scaleMat_one)
open RationalOrthogonalBasis (vecZero vecZero_matEq natCode_inj)
open RationalSignedInteger (natCode)
open RationalStarAlgebraTraceForm (isRatAlg isRatAlg_leftUnit regRep regRep_congr_matEq
  algMul algNorm_unit algNorm_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e d X Y : PTm n}

theorem homothety_refl (A : PTm n) (alg : Γ ⊢[PRAAx] isRatAlg E e d) :
    Γ ⊢[PRAAx] sameLattice (multiplied E A d e) (scaleMat (natCode one) A d d)
      d (identityMat d) (identityMat d) := by
  have eq := matEq_trans (matMul_congr_left A d d d (isRatAlg_leftUnit alg)) (matMul_id_left A d d)
  exact sameLattice_right (sameLattice_left (sameLattice_refl A d) (matEq_symm eq))
    (matEq_symm (scaleMat_one A d d))

theorem unit_live (alg : Γ ⊢[PRAAx] isRatAlg E e d) (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] neg (vecZero e d) := by
  unfold neg
  ipra_enter [hz] with [alg,hd]
  have eq := regRep_congr_matEq (E := E) (vecZero_matEq hz)
  exact succ_ne_zero (natCode_inj (r := one) (m := zero)
    (ipra_chain rationalEq_trans [rationalEq_symm (algNorm_unit E e d alg),
      determinant_congr_matEq _ _ d eq, algNorm_zero E d hd]))

theorem product_live (field : Γ ⊢[PRAAx] isRatField E e d)
    (hx : Γ ⊢[PRAAx] neg (vecZero X d)) (hy : Γ ⊢[PRAAx] neg (vecZero Y d)) :
    Γ ⊢[PRAAx] neg (vecZero (algMul E d X Y) d) := by
  have h := zero_reflect (X := regRep E d X) (Z := Y) (norm_nonzero field hx)
  exact .impI (hy.wk.impE (h.wk.impE Prf.hyp0))

#print axioms homothety_refl
#print axioms unit_live
#print axioms product_live

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
