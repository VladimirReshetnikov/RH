import IPRADerivations.Analysis.LinearAlgebra.Local.RationalDisjointCharts
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalDualSquareZero
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLatticePatch

/-! # One rational lattice change on a pair of dual summands

Use one multiplier for the entire chart sum, including its dual part.
Both directions of the resulting change preserve the pairing of the
compressed matrices exactly and fix the common kernel pointwise. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 21000

namespace LeanProofs.IPRA.Analysis.RationalSlicedFrame

open_ipra


open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open GaussianRationalRowIndependence (transpose)
open RationalBlockTriangular (zeroMat)
open RationalColumnDenominator (patchFactor)
open RationalIndependentColumns (complement)
open RationalMatrixAlgebra
open RationalMatrixTranspose (transpose_congr_matEq)
open RationalRadicalConjugacy (compress shear)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p B C F D X Y W m b r : PTm n}

theorem paired_chart (hp : Γ ⊢[PRAAx] prime p)
    (ib : Γ ⊢[PRAAx] integralRect p B m b) (ic : Γ ⊢[PRAAx] integralRect p C b m)
    (iF : Γ ⊢[PRAAx] integralRect p F m b) (iD : Γ ⊢[PRAAx] integralRect p D b m)
    (iy : Γ ⊢[PRAAx] integralRect p Y b b)
    (cb : Γ ⊢[PRAAx] matEq (matMul C B b m b) (identityMat b) b b)
    (df : Γ ⊢[PRAAx] matEq (matMul D F b m b) (identityMat b) b b)
    (cf : Γ ⊢[PRAAx] matEq (matMul C F b m b) (zeroMat b b) b b)
    (db : Γ ⊢[PRAAx] matEq (matMul D B b m b) (zeroMat b b) b b)
    (sq : Γ ⊢[PRAAx] matEq (matMul Y Y b b b) (zeroMat b b) b b) :
    let X := chartSum B C F D Y (dualMove Y b) m b b
    Γ ⊢[PRAAx] integralRect p X m m ⋏ matEq (matMul X X m m m) (zeroMat m m) m m ⋏
      matEq (compress C B X m b b) Y b b ⋏ matEq (compress D F X m b b) (dualMove Y b) b b :=
  disjoint_charts hp ib ic iF iD iy (dualMove_integral hp iy) cb df cf db sq (dualMove_square_zero sq)

theorem patchMove_pairing (p a k L : PTm n)
    (cb : Γ ⊢[PRAAx] matEq (matMul C B b m b) (identityMat b) b b)
    (df : Γ ⊢[PRAAx] matEq (matMul D F b m b) (identityMat b) b b)
    (u : Γ ⊢[PRAAx] matEq (compress C B X m b b) Y b b)
    (v : Γ ⊢[PRAAx] matEq (compress D F X m b b) (dualMove Y b) b b)
    (sq : Γ ⊢[PRAAx] matEq (matMul Y Y b b b) (zeroMat b b) b b) :
    let N := patchMove p a k L X m
    let S := complement N m
    let T := shear N m
    Γ ⊢[PRAAx] matEq (matMul (transpose (compress C B S m b b) b b)
      (compress D F S m b b) b b b) (identityMat b) b b ⋏
      matEq (matMul (transpose (compress C B T m b b) b b)
        (compress D F T m b b) b b b) (identityMat b) b b := by
  let ℓ := patchFactor p (a+k) L X m m
  ipra_obtain ⟨s,t⟩ := compress_patched_shears p a ℓ cb u
  ipra_obtain ⟨s',t'⟩ := compress_patched_shears p a ℓ df v
  ipra_obtain ⟨left,right⟩ := dualMove_patched_shears p a ℓ sq
  exact .andI (matEq_trans (matEq_matMul (transpose_congr_matEq s) s') left)
    (matEq_trans (matEq_matMul (transpose_congr_matEq t) t') right)

theorem patchMove_fixes (p a k L : PTm n)
    (xw : Γ ⊢[PRAAx] matEq (matMul X W m m r) (zeroMat m r) m r) :
    let N := patchMove p a k L X m
    Γ ⊢[PRAAx] matEq (matMul (complement N m) W m m r) W m r ⋏
      matEq (matMul (shear N m) W m m r) W m r := by
  dsimp only [patchMove,undoPower,complement,shear]
  refine .andI ?_ ?_ <;> ipra_mat_expr [xw]

#print axioms paired_chart
#print axioms patchMove_pairing
#print axioms patchMove_fixes

end LeanProofs.IPRA.Analysis.RationalSlicedFrame
