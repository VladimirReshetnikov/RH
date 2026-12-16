import IPRADerivations.Analysis.LinearAlgebra.Local.RationalSaturatedRestriction
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalFixedSpan
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIntersectionValues
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCoordinateInverse

/-! # Intersecting a saturated lattice with an image condition

For a rational family V of independent columns, compute a basis of
the integral vectors in its span for which G x belongs to M times
the integral column image of P. The span must map into the rational
image of P. We witness this on V, allowing rational coefficients. -/

set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 8800

namespace LeanProofs.IPRA.Analysis.RationalImageIntersection

open_ipra
open GaussianRationalSyntheticBounds (natCode)
open RationalIntegralSplitting (after_change)
open RationalIntegralBlocks (integerRect integer_mul)
open RationalIntegralProjection (rank readMap sectionOf selected image_coordinates
  fixed_of_scaled_image intersection)
open RationalLocalInversion (scaleMat)
open RationalMatrixAlgebra
open RationalPositiveDefiniteInverse (ratInv)
open RationalSaturation (restricted express reader saturated span_coordinates)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {V G P L X Y M a b m p k C : PTm n}

def tests (G P b m a : PTm n) := matMul (readMap P b m) G (rank P b m) b a

def basis (V G P a b m p M : PTm n) :=
  restricted (tests G P b m a) (RationalSaturation.basis V a p) (rank P b m) a p M

def coordinates (V G P X Y a b m p k M : PTm n) :=
  let q := rank P b m
  express (tests G P b m a) (RationalSaturation.basis V a p) (reader V a p) X
    (matMul (RationalIntegralProjection.map P b m) Y q m k) q a p k M

theorem recover
    (left : Γ ⊢[PRAAx] matEq (matMul L V p a p) (identityMat p) p p)
    (hm : Γ ⊢[PRAAx] le one M)
    (ix : Γ ⊢[PRAAx] integerRect X a k) (iy : Γ ⊢[PRAAx] integerRect Y m k)
    (span : Γ ⊢[PRAAx] matEq (matMul V C a p k) X a k)
    (eq : Γ ⊢[PRAAx] matEq (matMul G X b a k) (scaleMat (natCode M) (matMul P Y b m k) b k) b k) :
    let T := coordinates V G P X Y a b m p k M
    Γ ⊢[PRAAx] integerRect T p k ⋏ matEq (matMul (basis V G P a b m p M) T a p k) X a k := by
  have h := image_coordinates iy eq
  exact RationalSaturation.recover (saturated left).andE₂.andE₁ hm ix h.andE₁
    (span_coordinates left span) h.andE₂.andE₁

theorem in_span (G P b m M : PTm n)
    (left : Γ ⊢[PRAAx] matEq (matMul L V p a p) (identityMat p) p p) :
    let K := RationalSaturation.basis V a p
    let r := rank P b m
    let S := RationalScaledKernel.basis (matMul (tests G P b m a) K r a p) r p M
    let U := ratInv (matMul (reader V a p) V p a p) p
    Γ ⊢[PRAAx] matEq (matMul V (matMul U S p p p) a p p) (basis V G P a b m p M) a p :=
  matEq_trans (matEq_symm (matMul_assoc _ _ _ _ _ _ _))
    (matMul_congr_left _ a p p (RationalSaturation.same_span left))

theorem construct
    (left : Γ ⊢[PRAAx] matEq (matMul L V p a p) (identityMat p) p p)
    (hm : Γ ⊢[PRAAx] le one M)
    (eq : Γ ⊢[PRAAx] matEq (matMul G V b a p) (scaleMat (natCode M) (matMul P Y b m p) b p) b p) :
    let r := rank P b m
    let K := RationalSaturation.basis V a p
    let A := matMul (tests G P b m a) K r a p
    let S := RationalScaledKernel.basis A r p M
    let R := RationalScaledKernel.quotient A r p M
    let B := basis V G P a b m p M
    let Z := matMul (sectionOf P b m) R m r p
    let U := matMul (ratInv S p) (reader V a p) p p a
    Γ ⊢[PRAAx] integerRect B a p ⋏ matEq (matMul U B p a p) (identityMat p) p p ⋏
      integerRect Z m p ⋏ matEq (matMul G B b a p)
        (scaleMat (natCode M) (matMul P Z b m p) b p) b p := by
  intro r K A S R B Z U
  have sat := saturated left
  have sol := RationalScaledKernel.spec A r p hm
  have h := fixed_of_scaled_image eq
  let T := matMul (matMul P (sectionOf P b m) b m r) (readMap P b m) b r b
  have init := matEq_trans (matMul_assoc T G V b b a p) h
  have fixed := matEq_trans (matEq_symm (matMul_assoc T G K b b a p))
    (RationalSaturation.extend left init)
  have iz := integer_mul (selected (Γ := Γ) P b m).andE₂.andE₁ sol.andE₂.andE₂.andE₁
  exact .andI (integer_mul sat.andE₁ sol.andE₁)
    (.andI (after_change sat.andE₂.andE₂.andE₁ sol.andE₂.andE₁)
      (.andI iz (intersection fixed sol.andE₂.andE₂.andE₂)))

#print axioms recover
#print axioms construct

end LeanProofs.IPRA.Analysis.RationalImageIntersection
