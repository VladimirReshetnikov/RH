import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPlaneLabel
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalReadArrows

/-! # Transporting a square-zero numerator through a split chart

For rectangular B and C with C B = I, the embedding Y ↦ B Y C
preserves integrality and the relation Y² = 0. Compressing either
patched shear recovers the same shear on the smaller space.
The compression formulas need only the chart identity. -/

set_option autoImplicit false
set_option maxHeartbeats 940000
set_option maxRecDepth 19000

namespace LeanProofs.IPRA.Analysis.RationalSlicedFrame

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalBlockTriangular (zeroMat)
open RationalIndependentColumns (complement)
open RationalMatrixAlgebra
open RationalMatrixScaling (scaleMat)
open RationalRadicalConjugacy (compress embed compress_embed shear)
open RationalSignedInteger (natCode)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p m b B C X Y : PTm n}

theorem embed_square_zero
    (cb : Γ ⊢[PRAAx] matEq (matMul C B b m b) (identityMat b) b b)
    (sq : Γ ⊢[PRAAx] matEq (matMul Y Y b b b) (zeroMat b b) b b) :
    let X := embed B C Y m b b
    Γ ⊢[PRAAx] matEq (matMul X X m m m) (zeroMat m m) m m := by
  dsimp only [embed]
  ipra_mat_expr [cb,sq]

theorem square_zero_chart (hp : Γ ⊢[PRAAx] prime p)
    (ib : Γ ⊢[PRAAx] integralRect p B m b) (ic : Γ ⊢[PRAAx] integralRect p C b m)
    (iy : Γ ⊢[PRAAx] integralRect p Y b b)
    (cb : Γ ⊢[PRAAx] matEq (matMul C B b m b) (identityMat b) b b)
    (sq : Γ ⊢[PRAAx] matEq (matMul Y Y b b b) (zeroMat b b) b b) :
    let X := embed B C Y m b b
    Γ ⊢[PRAAx] integralRect p X m m ⋏ matEq (matMul X X m m m) (zeroMat m m) m m ⋏
      matEq (compress C B X m b b) Y b b :=
  ipra_and [embed_integral hp ib ic iy,embed_square_zero cb sq,compress_embed Y cb cb]

theorem compress_patched_shears (p a ℓ : PTm n)
    (cb : Γ ⊢[PRAAx] matEq (matMul C B b m b) (identityMat b) b b)
    (read : Γ ⊢[PRAAx] matEq (compress C B X m b b) Y b b) :
    let N := undoPower p a (scaleMat (natCode ℓ) X m m) m
    let M := undoPower p a (scaleMat (natCode ℓ) Y b b) b
    Γ ⊢[PRAAx] matEq (compress C B (complement N m) m b b) (complement M b) b b ⋏
      matEq (compress C B (shear N m) m b b) (shear M b) b b := by
  unfold compress at read
  dsimp only [undoPower,compress,complement,shear]
  refine .andI ?_ ?_ <;> ipra_mat_expr [cb,read]

theorem chart_patched_shears (p a ℓ Y : PTm n)
    (cb : Γ ⊢[PRAAx] matEq (matMul C B b m b) (identityMat b) b b) :
    let X := embed B C Y m b b
    let N := undoPower p a (scaleMat (natCode ℓ) X m m) m
    let M := undoPower p a (scaleMat (natCode ℓ) Y b b) b
    Γ ⊢[PRAAx] matEq (compress C B (complement N m) m b b) (complement M b) b b ⋏
      matEq (compress C B (shear N m) m b b) (shear M b) b b :=
  compress_patched_shears p a ℓ cb (compress_embed Y cb cb)

#print axioms embed_square_zero
#print axioms square_zero_chart
#print axioms compress_patched_shears
#print axioms chart_patched_shears

end LeanProofs.IPRA.Analysis.RationalSlicedFrame
