import IPRADerivations.Analysis.LinearAlgebra.Local.RationalSaturation
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalImageCoordinates
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalScaledKernel

/-! # Solving a congruence on a saturated span

Use the integral reader for the saturated lattice and solve the
rational divisibility problem in its coordinates. Every solution
in the span then has integral coordinates in the restricted basis. -/

set_option autoImplicit false
set_option maxHeartbeats 630000
set_option maxRecDepth 8600

namespace LeanProofs.IPRA.Analysis.RationalSaturation

open_ipra
open GaussianRationalSyntheticBounds (natCode)
open RationalIntegralBlocks (integerRect integer_mul)
open RationalLocalInversion (scaleMat)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {K D F X Y C M a p q k : PTm n}

def restricted (F K q a p M : PTm n) :=
  matMul K (RationalScaledKernel.basis (matMul F K q a p) q p M) a p p

def express (F K D X Y q a p k M : PTm n) :=
  RationalScaledKernel.coordinates (matMul F K q a p) (matMul D X p a k) Y q p k M

ipra_subst restricted [subst_matMul,RationalScaledKernel.subst_basis]
ipra_subst express [subst_matMul,RationalScaledKernel.subst_coordinates]

theorem recover
    (id : Γ ⊢[PRAAx] integerRect D p a) (hm : Γ ⊢[PRAAx] le one M)
    (ix : Γ ⊢[PRAAx] integerRect X a k) (iy : Γ ⊢[PRAAx] integerRect Y q k)
    (span : Γ ⊢[PRAAx] matEq (matMul K (matMul D X p a k) a p k) X a k)
    (eq : Γ ⊢[PRAAx] matEq (matMul F X q a k) (scaleMat (natCode M) Y q k) q k) :
    let B := express F K D X Y q a p k M
    Γ ⊢[PRAAx] integerRect B p k ⋏ matEq (matMul (restricted F K q a p M) B a p k) X a k := by
  have vals := matEq_trans (matMul_assoc F K _ q a p k)
    (matEq_trans (matMul_congr_right _ q a k span) eq)
  have h := RationalScaledKernel.recover hm (integer_mul id ix) iy vals
  exact .andI h.andE₁ (matEq_trans (matMul_assoc _ _ _ _ _ _ _)
    (matEq_trans (matMul_congr_right K a p k h.andE₂) span))

theorem span_coordinates {V L : PTm n}
    (left : Γ ⊢[PRAAx] matEq (matMul L V p a p) (identityMat p) p p)
    (eq : Γ ⊢[PRAAx] matEq (matMul V C a p k) X a k) :
    Γ ⊢[PRAAx] matEq (matMul (basis V a p) (matMul (reader V a p) X p a k) a p k) X a k := by
  have proj := (saturated left).andE₂.andE₂.andE₂.andE₁
  let K := basis V a p
  let D := reader V a p
  have dx := matEq_trans (matMul_congr_right D p a k (matEq_symm eq))
    (matEq_symm (matMul_assoc D V C p a p k))
  exact matEq_trans (matMul_congr_right K a p k dx)
    (matEq_trans (matEq_symm (matMul_assoc K _ C a p p k))
      (matEq_trans (matMul_congr_left _ a p k proj) eq))

#print axioms recover
#print axioms span_coordinates

end LeanProofs.IPRA.Analysis.RationalSaturation
