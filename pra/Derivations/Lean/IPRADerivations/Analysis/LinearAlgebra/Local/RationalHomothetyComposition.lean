import IPRADerivations.Analysis.LinearAlgebra.Local.RationalHomothetyNorm
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLatticeComposition
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalNaturalCongruence

/-! # Composition of lattice homotheties

Apply the first multiplier to the second lattice relation, then
compose with the first relation dilated by the second scalar.
The order of the multipliers matters in a general algebra. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open RationalCosetCode (sameLattice sameLattice_image sameLattice_left sameLattice_right
  sameLattice_scale sameLattice_trans)
open RationalMatrixAlgebra (matEq matEq_symm matEq_trans matMul matMul_assoc matMul_congr_left)
open RationalMatrixScaling (scaleMat scaleMat_mul_left)
open RationalMatrixValuation (nat_scale_mul nat_scale_congr)
open RationalSignedInteger (natCode)
open RationalStarAlgebraTraceForm (isRatAlg regRep algMul regRep_algMul)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e d A B C X Y b c U V P Q : PTm n}

theorem multiplied_product (C X Y : PTm n) (alg : Γ ⊢[PRAAx] isRatAlg E e d) :
    Γ ⊢[PRAAx] matEq (multiplied E C d (algMul E d X Y))
      (multiplied E (multiplied E C d Y) d X) d d :=
  matEq_trans (matMul_congr_left C d d d (regRep_algMul E e d X Y alg))
    (matMul_assoc (regRep E d X) (regRep E d Y) C d d d d)

theorem homothety_trans (alg : Γ ⊢[PRAAx] isRatAlg E e d)
    (h : Γ ⊢[PRAAx] sameLattice (multiplied E B d X) (scaleMat (natCode b) A d d) d U V)
    (k : Γ ⊢[PRAAx] sameLattice (multiplied E C d Y) (scaleMat (natCode c) B d d) d P Q) :
    Γ ⊢[PRAAx] sameLattice (multiplied E C d (algMul E d X Y)) (scaleMat (natCode (b*c)) A d d)
      d (matMul P U d d d) (matMul V Q d d d) := by
  have step := sameLattice_left (sameLattice_image (regRep E d X) k)
    (matEq_symm (multiplied_product C X Y alg))
  have mid := sameLattice_right step (scaleMat_mul_left (natCode c) (regRep E d X) B d d d)
  have last := sameLattice_right (sameLattice_scale c h)
    (matEq_trans (nat_scale_mul c b A d d) (nat_scale_congr A d d (mul_comm c b)))
  exact sameLattice_trans mid last

#print axioms multiplied_product
#print axioms homothety_trans

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
