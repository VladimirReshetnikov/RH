import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIdealUnitAction
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalHomothetyNorm
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLatticeComposition

/-! # Changing a homothety multiplier by a unit

On a stable lattice the multipliers X and Xu have the same image.
Composing the integral witnesses keeps the normalized target fixed. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open RationalCosetCode (sameLattice sameLattice_image sameLattice_left sameLattice_trans)
open RationalIntegralAdjugate (weight)
open RationalIntegralBlocks (integerBasis integerRect)
open RationalMatrixAlgebra (matEq matMul matEq_symm matEq_trans matMul_replace_left)
open RationalStarAlgebraTraceForm (isCommRatAlg algMul regRep regRep_algMul regRep_congr_matEq)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e d A B X Y U V u w : PTm n}

theorem multiplied_associate (comm : Γ ⊢[PRAAx] isCommRatAlg E e d)
    (base : Γ ⊢[PRAAx] integerBasis E d)
    (ib : Γ ⊢[PRAAx] integerRect B d d) (pb : Γ ⊢[PRAAx] le one (weight B d))
    (hd : Γ ⊢[PRAAx] le one d) (stable : Γ ⊢[PRAAx] stableLattice E B d)
    (inv : Γ ⊢[PRAAx] inversePair E e d u w)
    (eq : Γ ⊢[PRAAx] matEq (algMul E d X u) Y d one) :
    Γ ⊢[PRAAx] sameLattice (multiplied E B d Y) (multiplied E B d X) d
      (idealAction E B d w) (idealAction E B d u) := by
  have h := sameLattice_image (regRep E d X) (ideal_unit_action comm base ib pb hd stable inv)
  have prod := matEq_trans (matEq_symm (regRep_algMul E e d X u comm.andE₁))
    (regRep_congr_matEq (E := E) eq)
  exact sameLattice_left h (matMul_replace_left B d prod)

theorem homothety_associate (comm : Γ ⊢[PRAAx] isCommRatAlg E e d)
    (base : Γ ⊢[PRAAx] integerBasis E d)
    (ib : Γ ⊢[PRAAx] integerRect B d d) (pb : Γ ⊢[PRAAx] le one (weight B d))
    (hd : Γ ⊢[PRAAx] le one d) (stable : Γ ⊢[PRAAx] stableLattice E B d)
    (inv : Γ ⊢[PRAAx] inversePair E e d u w)
    (eq : Γ ⊢[PRAAx] matEq (algMul E d X u) Y d one)
    (span : Γ ⊢[PRAAx] sameLattice (multiplied E B d X) (scaledTarget A B d) d U V) :
    Γ ⊢[PRAAx] sameLattice (multiplied E B d Y) (scaledTarget A B d) d
      (matMul (idealAction E B d w) U d d d) (matMul V (idealAction E B d u) d d d) :=
  sameLattice_trans (multiplied_associate comm base ib pb hd stable inv eq) span

#print axioms multiplied_associate
#print axioms homothety_associate

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
