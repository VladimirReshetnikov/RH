import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalStarDifference
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalAdjugateColumn
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalColumnKey
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalFieldIndexReduction
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalKernelCoordinates

/-! # Equal positive norm keys give explicit integral unit multipliers

For a difference Y−X of the form h(X) Z, the multiplier from X to Y
is adj(L(X)) Z + e. The reverse transition gives its integral inverse
by cancellation. Positive absolute norm suffices for cancellation. -/

set_option autoImplicit false
set_option maxRecDepth 15500
set_option maxHeartbeats 830000

namespace LeanProofs.IPRA.Analysis.RationalColumnKey

open_ipra
open RationalBlockTriangular (matAdd subst_matAdd matAdd_congr_matEq)
open RationalGaugeMinimum (image_adjugate)
open RationalIntegralAdjugate (adj subst_adj integral)
open RationalIntegralBlocks (integerBasis integerRect integer_regular integer_add integer_mul)
open RationalIntegralRepresentation (norm subst_norm)
open RationalKernelProduct (cancel_left)
open RationalLatticeBox (quotient subst_quotient)
open RationalMatrixAlgebra (matEq matMul subst_matMul matEq_trans matEq_symm matMul_congr_left)
open RationalMatrixDistributivity (matMul_add_right)
open RationalMatrixTraceAndProjectors (matAdd_sub_cancel)
open RationalSelectedTests (algMul_assoc)
open RationalStarAlgebraTraceForm (isRatAlg algMul regRep subst_regRep regRep_congr_matEq algCoords_regRep)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e d H X Y V W : PTm n}

def transition (E e d X Y : PTm n) :=
  matAdd (matMul (adj (regRep E d X) d) (quotient (norm E d X) Y X d) d d one) e d one

ipra_subst transition [subst_matAdd,subst_matMul,subst_adj,subst_regRep,subst_quotient,subst_norm]

theorem transition_spec (alg : Γ ⊢[PRAAx] isRatAlg E e d)
    (base : Γ ⊢[PRAAx] integerBasis E d) (ie : Γ ⊢[PRAAx] integerRect e d one)
    (ix : Γ ⊢[PRAAx] integerRect X d one) (iy : Γ ⊢[PRAAx] integerRect Y d one)
    (px : Γ ⊢[PRAAx] le one (norm E d X)) (cx : Γ ⊢[PRAAx] le (norm E d X) H)
    (py : Γ ⊢[PRAAx] le one (norm E d Y)) (cy : Γ ⊢[PRAAx] le (norm E d Y) H)
    (eq : Γ ⊢[PRAAx] key X d (norm E d X) H ≐ key Y d (norm E d Y) H) :
    Γ ⊢[PRAAx] integerRect (transition E e d X Y) d one ⋏
      matEq (algMul E d X (transition E e d X Y)) Y d one := by
  have diff := (key_quotient iy ix py cy px cx eq.eqSymm).andE₂
  have ir := integer_regular base ix
  refine .andI (integer_add (integer_mul (integral ir px) diff.andE₁) ie) ?_
  have image := matEq_trans (image_adjugate (quotient (norm E d X) Y X d) ir px)
    (matEq_symm diff.andE₂)
  exact ipra_chain matEq_trans [
    matMul_add_right (regRep E d X) _ e d d one,
    matAdd_congr_matEq image (algCoords_regRep E e d X alg),
    matAdd_sub_cancel Y X d one]

theorem inverse_of_cycle (alg : Γ ⊢[PRAAx] isRatAlg E e d)
    (px : Γ ⊢[PRAAx] le one (norm E d X))
    (forward : Γ ⊢[PRAAx] matEq (algMul E d X V) Y d one)
    (back : Γ ⊢[PRAAx] matEq (algMul E d Y W) X d one) :
    Γ ⊢[PRAAx] matEq (algMul E d V W) e d one := by
  refine cancel_left (G := regRep E d X) px ?_
  exact ipra_chain matEq_trans [
    matEq_symm (algMul_assoc alg X V W),
    matMul_congr_left W d d one (regRep_congr_matEq (E := E) forward),
    back,
    matEq_symm (algCoords_regRep E e d X alg)]

theorem unit_of_key (alg : Γ ⊢[PRAAx] isRatAlg E e d)
    (base : Γ ⊢[PRAAx] integerBasis E d) (ie : Γ ⊢[PRAAx] integerRect e d one)
    (ix : Γ ⊢[PRAAx] integerRect X d one) (iy : Γ ⊢[PRAAx] integerRect Y d one)
    (px : Γ ⊢[PRAAx] le one (norm E d X)) (cx : Γ ⊢[PRAAx] le (norm E d X) H)
    (py : Γ ⊢[PRAAx] le one (norm E d Y)) (cy : Γ ⊢[PRAAx] le (norm E d Y) H)
    (eq : Γ ⊢[PRAAx] key X d (norm E d X) H ≐ key Y d (norm E d Y) H) :
    let V := transition E e d X Y
    let W := transition E e d Y X
    Γ ⊢[PRAAx] integerRect V d one ⋏ integerRect W d one ⋏
      matEq (algMul E d X V) Y d one ⋏ matEq (algMul E d Y W) X d one ⋏
      matEq (algMul E d V W) e d one ⋏ matEq (algMul E d W V) e d one := by
  have a := transition_spec alg base ie ix iy px cx py cy eq
  have b := transition_spec alg base ie iy ix py cy px cx eq.eqSymm
  exact ipra_and [a.andE₁,b.andE₁,a.andE₂,b.andE₂,
    inverse_of_cycle alg px a.andE₂ b.andE₂,inverse_of_cycle alg py b.andE₂ a.andE₂]

#print axioms subst_transition
#print axioms transition_spec
#print axioms inverse_of_cycle
#print axioms unit_of_key

end LeanProofs.IPRA.Analysis.RationalColumnKey
