import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceIntegralCoordinates

/-! # The cleared negative rows in the original basis

The last two coordinates contribute I and N times I. The positive
similarity drops out of the projection, including after extension by
the hyperbolic summands. -/

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace LeanProofs.IPRA.Analysis.RationalIntegralPlane

open_ipra
open GaussianRationalSyntheticBounds (natCode)
open RationalBlockMatrices (hcatMat)
open RationalBlockPartitions (lower)
open RationalBlockTriangular (zeroMat matEq_hcatMat matMul_zero_right)
open RationalDivision (rationalEq_refl)
open RationalLocalInversion (scaleMat subst_scaleMat scaleMat_congr_matEq scaleMat_eq_mul_left)
open RationalLocalLattice (matMul_hcat_right)
open RationalMatrixAlgebra
open RationalSelectedTests (scale_hcat)

variable {n : ℕ} {Γ : List (Fm PTm n)} {N g t h d p A L : PTm n}

def lastBlock (N k h : PTm n) :=
  let I := identityMat h
  hcatMat (zeroMat h k) (hcatMat I (scaleMat (natCode N) I h h) h h h) h k (h+h)

def negativeProjection (N k p h r : PTm n) :=
  hcatMat (lastBlock N k h) (zeroMat h (r+r)) h (p+h) (r+r)

private theorem scale_zero (s b a : PTm n) :
    Γ ⊢[PRAAx] matEq (scaleMat s (zeroMat b a) b a) (zeroMat b a) b a :=
  matEq_trans (scaleMat_eq_mul_left _ _ b a) (matMul_zero_right b b a _)

theorem scaled_middle (P k h : PTm n) (hn : Γ ⊢[PRAAx] le one N) :
    let b := k+(h+h)
    Γ ⊢[PRAAx] matEq
      (scaleMat (natCode N) (matMul (lower (k+h) h) (middleChange P N k h) h b b) h b)
      (lastBlock N k h) h b := by
  have row := lower_projection (Γ := Γ) P N k h
  have scaled := matEq_trans (scaleMat_congr_matEq (rationalEq_refl (natCode N)) row)
    (scale_hcat _ _ _ _ _ _)
  exact matEq_trans scaled (matEq_hcatMat (scale_zero _ _ _) (change_lower P h hn))

theorem extend_projection (a : PTm n)
    (bot : Γ ⊢[PRAAx] matEq (scaleMat (natCode N) (matMul (lower p h) A h (p+h) (p+h))
      h (p+h)) L h (p+h)) :
    let b := p+h
    Γ ⊢[PRAAx] matEq (scaleMat (natCode N)
      (matMul (lower p h) (extend A b a) h b (b+a)) h (b+a))
      (hcatMat L (zeroMat h a) h b a) h (b+a) := by
  intro b
  have eq := matEq_trans (matMul_hcat_right (Γ := Γ) (lower p h) A (zeroMat b a) h b b a)
    (matEq_hcatMat (matEq_refl _ _ _) (matMul_zero_right h b a (lower p h)))
  have split := matEq_trans (scaleMat_congr_matEq (rationalEq_refl (natCode N)) eq)
    (scale_hcat _ _ _ _ _ _)
  exact matEq_trans split (matEq_hcatMat bot (scale_zero _ _ _))

theorem scaled_projection (P : PTm n) (pos : Γ ⊢[PRAAx] le one g)
    (dim : Γ ⊢[PRAAx] d ≐ g*h+h+(t*h+t*h)) (hn : Γ ⊢[PRAAx] le one N) :
    let x := coordinates P N g t h
    Γ ⊢[PRAAx] matEq (scaleMat (natCode N) x.negPart h d)
      (negativeProjection N (monus g one*h) (g*h) h (t*h)) h d := by
  intro x
  let s := monus g one
  let k := s*h
  have rank : Γ ⊢[PRAAx] g ≐ s+one := (eq_add_of_le pos).eqTrans (add_comm _ _)
  have eq : Γ ⊢[PRAAx] g*h ≐ s*h+h := (congrMul rank (.eqRefl h)).eqTrans (by ipra_ring)
  have base : Γ ⊢[PRAAx] matEq
      (scaleMat (natCode N) (matMul (lower (g*h) h) (middleChange P N k h)
        h (g*h+h) (g*h+h)) h (g*h+h)) (lastBlock N k h) h (g*h+h) := by
    ipra_rw [eq,add_assoc k h h] using [subst_matEq,subst_scaleMat,subst_matMul,
      RationalBlockPartitions.subst_lower]
    exact scaled_middle P k h hn
  ipra_rw [dim] using [subst_matEq,subst_scaleMat]
  exact extend_projection (t*h+t*h) base

#print axioms scaled_projection

end LeanProofs.IPRA.Analysis.RationalIntegralPlane
