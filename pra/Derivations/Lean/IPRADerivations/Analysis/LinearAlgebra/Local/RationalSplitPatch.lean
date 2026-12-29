import IPRADerivations.Analysis.LinearAlgebra.Local.RationalChartCorrection
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPairedPatch
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalSlicedFrame

/-! # Patching the two halves of a split basis

An approximate chart can first be corrected at its full precision.
Cutting the columns of the basis and rows of the inverse into equal
halves exhibits two disjoint charts for a map and its dual. -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 23000

namespace LeanProofs.IPRA.Analysis.RationalSlicedFrame

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open GaussianRationalRowIndependence (transpose)
open RationalBlockMatrices (subMat subst_subMat)
open RationalBlockTriangular (zeroMat)
open RationalIndependentColumns (complement)
open RationalMatrixAlgebra
open RationalMatrixValuation (modAt correctedInverse corrected_inverse)
open RationalRadicalConjugacy (compress shear)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p s V U L Y m b : PTm n}

theorem corrected_unimodular (hp : Γ ⊢[PRAAx] prime p) (hs : Γ ⊢[PRAAx] le one s)
    (iv : Γ ⊢[PRAAx] integralRect p V m m) (iu : Γ ⊢[PRAAx] integralRect p U m m)
    (vu : Γ ⊢[PRAAx] modAt p s (matMul V U m m m) (identityMat m) m m) :
    let L := correctedInverse p V U m m
    Γ ⊢[PRAAx] unimodular p L V m ⋏ modAt p s L U m m := by
  ipra_obtain ⟨il,vl,lv,near⟩ := corrected_inverse hp hs iu vu
  exact .andI (ipra_and [il,iv,lv,vl]) near

def splitNumerator (L V Y m b : PTm n) :=
  chartSum (subMat V zero zero m b) (subMat L zero zero b m)
    (subMat V zero b m b) (subMat L b zero b m) Y (dualMove Y b) m b b

ipra_subst splitNumerator [subst_chartSum,subst_subMat,subst_dualMove]

theorem split_patch (a k H : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (inv : Γ ⊢[PRAAx] unimodular p L V m) (dim : Γ ⊢[PRAAx] m ≐ b+b)
    (iy : Γ ⊢[PRAAx] integralRect p Y b b)
    (sq : Γ ⊢[PRAAx] matEq (matMul Y Y b b b) (zeroMat b b) b b) :
    let B := subMat V zero zero m b
    let C := subMat L zero zero b m
    let F := subMat V zero b m b
    let D := subMat L b zero b m
    let X := splitNumerator L V Y m b
    let N := patchMove p a k H X m
    let S := complement N m
    let T := shear N m
    Γ ⊢[PRAAx] integralRect p X m m ⋏ matEq (matMul X X m m m) (zeroMat m m) m m ⋏
      matEq (compress C B X m b b) Y b b ⋏ matEq (compress D F X m b b) (dualMove Y b) b b ⋏
      matEq (matMul (transpose (compress C B S m b b) b b) (compress D F S m b b) b b b)
        (identityMat b) b b ⋏
      matEq (matMul (transpose (compress C B T m b b) b b) (compress D F T m b b) b b b)
        (identityMat b) b b := by
  ipra_obtain ⟨ib,ic,iF,iD,cb,df,cf,db,_⟩ := frame inv dim
  ipra_obtain ⟨ix,xx,u,v⟩ := paired_chart hp ib ic iF iD iy cb df cf db sq
  exact ipra_and [ix,xx,u,v,patchMove_pairing p a k H cb df u v sq]

#print axioms corrected_unimodular
#print axioms subst_splitNumerator
#print axioms split_patch

end LeanProofs.IPRA.Analysis.RationalSlicedFrame
