import IPRADerivations.Analysis.LinearAlgebra.Local.RationalDualRetraction
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalImageProjection
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalMatrixDenominator
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalDualClearing

/-! # Integral coordinates on a rational column image

Suppose the columns picked out by J span the image of P over the
rationals, with coordinate map C and C J = I. Clearing C directly
can introduce an unwanted index. Instead, take the lattice of all
vectors that Cᵀ maps to integral columns. Its basis S gives the
integral map B = (Cᵀ S)ᵀ with an integral section H and P H B = P. -/

set_option autoImplicit false
set_option maxHeartbeats 450000

namespace LeanProofs.IPRA.Analysis.RationalIntegralProjection

open_ipra
open GaussianRationalRowIndependence (transpose subst_transpose)
open GaussianRationalSyntheticBounds (natCode subst_natCode)
open RationalDualRetraction (sectionMat subst_sectionMat section_spec integer_transpose)
open RationalImageProjection (restrict project)
open RationalIntegralBlocks (integerRect)
open RationalKernelProduct (levelRestriction regular)
open RationalLevelBasis (quotient subst_quotient unscale)
open RationalLocalInversion (scaleMat subst_scaleMat)
open RationalMatrixAlgebra
open RationalMatrixDenominator (clear subst_clear)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {P J C b m q S R U N : PTm n}

def denom (C q m : PTm n) := clear (transpose C q m) m q
def cleared (C q m : PTm n) := scaleMat (natCode (denom C q m)) (transpose C q m) m q
def tests (C q m : PTm n) := transpose (quotient (cleared C q m) q m (denom C q m)) m q
def lift (C J q m : PTm n) :=
  sectionMat J (RationalLevelBasis.left (cleared C q m) q m (denom C q m)) m q

ipra_subst denom [subst_clear,subst_transpose]
ipra_subst cleared [subst_scaleMat,subst_natCode,subst_denom,subst_transpose]
ipra_subst tests [subst_transpose,subst_quotient,subst_cleared,subst_denom]
ipra_subst lift [subst_sectionMat,RationalLevelBasis.subst_left,subst_cleared,subst_denom]

def projection (P B H b m q : PTm n) :=
  integerRect B q m ⋏ integerRect H m q ⋏
  matEq (matMul B H q m q) (identityMat q) q q ⋏
  matEq (matMul (matMul P H b m q) B b q m) P b m

theorem from_dual
    (ij : Γ ⊢[PRAAx] integerRect J m q)
    (cj : Γ ⊢[PRAAx] matEq (matMul C J q m q) (identityMat q) q q)
    (pc : Γ ⊢[PRAAx] matEq (matMul (matMul P J b m q) C b q m) P b m)
    (hn : Γ ⊢[PRAAx] le one N)
    (h : Γ ⊢[PRAAx] levelRestriction N S q m
      (scaleMat (natCode N) (transpose C q m) m q) R U m ⋏ integerRect R m q) :
    Γ ⊢[PRAAx] projection P (transpose R m q) (sectionMat J U m q) b m q := by
  have nz := (regular hn h.andE₁).andE₂
  have cs := unscale hn h.andE₁
  have dual := h.andE₁
  unfold levelRestriction at dual
  ipra_rcases dual as ⟨_,_,_,iu,_,inv⟩
  have rh := section_spec ij iu inv (restrict cj cs)
  exact .andI (integer_transpose h.andE₂) (.andI rh.andE₁
    (.andI rh.andE₂ (project pc nz cs rh.andE₂)))

theorem construct
    (ij : Γ ⊢[PRAAx] integerRect J m q)
    (cj : Γ ⊢[PRAAx] matEq (matMul C J q m q) (identityMat q) q q)
    (pc : Γ ⊢[PRAAx] matEq (matMul (matMul P J b m q) C b q m) P b m) :
    Γ ⊢[PRAAx] projection P (tests C q m) (lift C J q m) b m q := by
  have hn := RationalMatrixDenominator.positive (Γ := Γ) (transpose C q m) m q
  have iw := RationalMatrixDenominator.integer (Γ := Γ) (transpose C q m) m q
  exact from_dual ij cj pc hn (RationalLevelBasis.spec iw hn (le_refl _))

#print axioms construct

end LeanProofs.IPRA.Analysis.RationalIntegralProjection
