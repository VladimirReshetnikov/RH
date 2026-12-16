import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTransportScale
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSchurUnitarySize
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalNormTransfer

/-! # Projected sums with independent mass bounds

The two mass bounds can be supplied separately. This permits using
different counting arguments for the direct and inverse terms. -/

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 7500

namespace LeanProofs.IPRA.Analysis

open_ipra
open GaussianRationalSyntheticBounds (natCode)
open RationalArgmin (rationalLE)
open RationalArithmetic (multiply)
open RationalEnergyComparison (transfer_bound)
open RationalIndependentColumns (isometries)
open RationalMatrixAlgebra (matEq matMul)
open RationalMatrixAverages (weighted)
open RationalMetricTraceInequalities (hsNormSq orthProjector projected_bound schurScalars
  schur_unitary_sum)
open RationalSymmetricFactorization (symmetric positivePivots)

/-- A list of scalar multiples of isometries with two weight functions. -/
structure SchurSum (n : ℕ) where
  c : PTm 2
  F : PTm 2
  W : PTm 2
  V : PTm 2
  N : PTm n
  w : PTm n
  x : PTm n
  y : PTm n
  z : PTm n
  D : PTm n
  R : PTm n

namespace SchurSum

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {H m L Q Z A B d r : PTm n}

def value (s : SchurSum n) (m : PTm n) := weighted s.c s.F s.N s.w s.x m
def forward (s : SchurSum n) := ap2 (sumF s.W) s.N s.y
def reverse (s : SchurSum n) := ap2 (sumF s.V) s.N s.z

def represents (s : SchurSum n) (H m L Q Z : PTm n) :=
  le one s.D ⋏ isometries s.F H s.N m s.x ⋏ schurScalars s.c s.W s.V s.N s.w s.y s.z s.D s.R ⋏
  matEq (matMul (matMul L (s.value m) m m m) Q m m m) Z m m

theorem projected (s : SchurSum n)
    (sh : Γ ⊢[PRAAx] symmetric H m) (ph : Γ ⊢[PRAAx] positivePivots H m)
    (left : Γ ⊢[PRAAx] orthProjector H L m) (right : Γ ⊢[PRAAx] orthProjector H Q m)
    (rep : Γ ⊢[PRAAx] s.represents H m L Q Z)
    (fwd : Γ ⊢[PRAAx] le s.forward A) (rev : Γ ⊢[PRAAx] le s.reverse B)
    (price : Γ ⊢[PRAAx] le (d*(A*B*(s.R*m))) (r*s.D)) :
    Γ ⊢[PRAAx] rationalLE (multiply (natCode d) (hsNormSq H H Z m m)) (natCode r) := by
  unfold represents at rep
  ipra_rcases rep as ⟨pos,iso,cost,eq⟩
  have h := projected_bound sh ph left right eq (schur_unitary_sum sh ph iso cost)
  exact transfer_bound pos h (le_trans
    (mul_le_mul_left d (mul_le_mul_right (s.R*m) (Common.mul_le_mul fwd rev))) price)

#print axioms projected

end SchurSum
end LeanProofs.IPRA.Analysis
