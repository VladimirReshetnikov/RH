import IPRADerivations.Analysis.LinearAlgebra.Local.RationalHeightTransfer

/-! # Changing representatives during a height descent

The carried column is X·(a·u). Replacing Y = X·V by X while
updating u to V·u leaves the column unchanged. The adjacent step
from X to Z then costs only the height factor for adj(L(X)) Z. -/

set_option autoImplicit false
set_option maxRecDepth 12500

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open RationalColumnHeight (height height_congr)
open RationalCoupled (algMul_comm)
open RationalDeterminantFamily (boundedEntries)
open RationalIntegralAdjugate (adj)
open RationalIntegralBlocks (integerBasis integerRect)
open RationalMatrixAlgebra (matEq matEq_refl matEq_trans matEq_symm matMul matMul_congr_left
  matMul_congr_right matMul_id_left)
open RationalSelectedTests (algMul_assoc algMul_left_comm)
open RationalStarAlgebraTraceForm (algMul subst_algMul regRep regRep_congr_matEq isCommRatAlg
  algCoords_regRep isRatAlg_leftUnit)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e d D a X Y Z V u J : PTm n}

def orbit (E d a X u : PTm n) := algMul E d X (algMul E d a u)

ipra_subst orbit [subst_algMul]

theorem integer_orbit (base : Γ ⊢[PRAAx] integerBasis E d)
    (ia : Γ ⊢[PRAAx] integerRect a d one) (ix : Γ ⊢[PRAAx] integerRect X d one)
    (iu : Γ ⊢[PRAAx] integerRect u d one) :
    Γ ⊢[PRAAx] integerRect (orbit E d a X u) d one :=
  integer_product base ix (integer_product base ia iu)

theorem orbit_start (alg : Γ ⊢[PRAAx] isCommRatAlg E e d) (a X : PTm n) :
    Γ ⊢[PRAAx] matEq (orbit E d a X e) (algMul E d a X) d one :=
  matEq_trans (matMul_congr_right (regRep E d X) d d one
    (algCoords_regRep E e d a alg.andE₁)) (algMul_comm alg X a)

theorem orbit_end (alg : Γ ⊢[PRAAx] isCommRatAlg E e d) (a u : PTm n) :
    Γ ⊢[PRAAx] matEq (orbit E d a e u) (algMul E d a u) d one :=
  matEq_trans (matMul_congr_left (algMul E d a u) d d one (isRatAlg_leftUnit alg.andE₁))
    (matMul_id_left _ _ _)

theorem orbit_start_height (alg : Γ ⊢[PRAAx] isCommRatAlg E e d)
    (base : Γ ⊢[PRAAx] integerBasis E d) (ie : Γ ⊢[PRAAx] integerRect e d one)
    (ia : Γ ⊢[PRAAx] integerRect a d one) (ix : Γ ⊢[PRAAx] integerRect X d one) :
    Γ ⊢[PRAAx] height (orbit E d a X e) d ≐ height (algMul E d a X) d :=
  height_congr (integer_orbit base ia ix ie) (integer_product base ia ix) (orbit_start alg a X)

theorem orbit_end_height (alg : Γ ⊢[PRAAx] isCommRatAlg E e d)
    (base : Γ ⊢[PRAAx] integerBasis E d) (ie : Γ ⊢[PRAAx] integerRect e d one)
    (ia : Γ ⊢[PRAAx] integerRect a d one) (iu : Γ ⊢[PRAAx] integerRect u d one) :
    Γ ⊢[PRAAx] height (orbit E d a e u) d ≐ height (algMul E d a u) d :=
  height_congr (integer_orbit base ia ie iu) (integer_product base ia iu) (orbit_end alg a u)

theorem orbit_replace (alg : Γ ⊢[PRAAx] isCommRatAlg E e d) (a u : PTm n)
    (eq : Γ ⊢[PRAAx] matEq (algMul E d X V) Y d one) :
    Γ ⊢[PRAAx] matEq (orbit E d a Y u) (orbit E d a X (algMul E d V u)) d one :=
  ipra_chain matEq_trans [
    matMul_congr_left (algMul E d a u) d d one (regRep_congr_matEq (E := E) (matEq_symm eq)),
    algMul_assoc alg.andE₁ X V (algMul E d a u),
    matMul_congr_right (regRep E d X) d d one (algMul_left_comm alg V a u)]

theorem orbit_transfer (alg : Γ ⊢[PRAAx] isCommRatAlg E e d)
    (base : Γ ⊢[PRAAx] integerBasis E d) (cap : Γ ⊢[PRAAx] boundedEntries E d d D)
    (ia : Γ ⊢[PRAAx] integerRect a d one) (ix : Γ ⊢[PRAAx] integerRect X d one)
    (iy : Γ ⊢[PRAAx] integerRect Y d one) (iz : Γ ⊢[PRAAx] integerRect Z d one)
    (iv : Γ ⊢[PRAAx] integerRect V d one) (iu : Γ ⊢[PRAAx] integerRect u d one)
    (nz : Γ ⊢[PRAAx] le one (norm E d X))
    (bound : Γ ⊢[PRAAx] le (height (matMul (adj (regRep E d X) d) Z d d one) d) J)
    (eq : Γ ⊢[PRAAx] matEq (algMul E d X V) Y d one) :
    Γ ⊢[PRAAx] le (height (orbit E d a Z (algMul E d V u)) d)
      (factor d D * J * height (orbit E d a Y u) d) :=
  height_transfer (A := algMul E d a (algMul E d V u)) alg base cap ix iz
    (integer_orbit base ia iy iu) (integer_orbit base ia iz (integer_product base iv iu))
    nz bound (orbit_replace alg a u eq) (matEq_refl _ d one)

#print axioms subst_orbit
#print axioms integer_orbit
#print axioms orbit_start
#print axioms orbit_end
#print axioms orbit_start_height
#print axioms orbit_end_height
#print axioms orbit_replace
#print axioms orbit_transfer

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
