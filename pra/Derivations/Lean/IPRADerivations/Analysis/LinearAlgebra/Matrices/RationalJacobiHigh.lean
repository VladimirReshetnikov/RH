import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalJacobiNormalization

/-! # Jacobi rotation for a large diagonal difference

Take t = p/(4h) in the rational parametrization of the circle.
Clearing (4h)² before constructing the codes leaves a single positive
denominator. The two factors bounding the new pivot have nonnegative
coefficients in p² and h² − p². -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000

namespace LeanProofs.IPRA.Analysis.RationalJacobi

open_ipra
open RationalArgmin (rationalLE)
open RationalArithmetic (add multiply)
open RationalDivision (positive subtract divide)
open RationalSignedInteger (natCode)
open RationalScalarRing

variable {n : ℕ} {Γ : List (Fm PTm n)} {h p : PTm n}

def base (h : PTm n) := multiply (natCode (num 16)) (sq h)
def denom (h p : PTm n) := add (sq p) (base h)
def highCos (h p : PTm n) := divide (subtract (base h) (sq p)) (denom h p)
def highSin (h p : PTm n) := divide (multiply (natCode (num 8)) (multiply h p)) (denom h p)

ipra_subst base [subst_sq]
ipra_subst denom [subst_base,subst_sq]
ipra_subst highCos [subst_base,subst_sq,subst_denom]
ipra_subst highSin [subst_denom]

theorem denom_positive (h : PTm n) (hp : Γ ⊢[PRAAx] positive (sq p)) :
    Γ ⊢[PRAAx] positive (denom h p) := by
  apply derivePos
  ipra_scalar_norm [denom,base,sq]
  have q := pos hp
  ipra_scalar_norm [sq] at q
  convert q.add ((natural 16).mul (square (value Γ h))) using 1
  ring

theorem high_margin (h p : Scalar Γ) (large : NN (h*h-p*p)) :
    NN (margin h p (16*(h*h)-p*p) (8*(h*p)) (p*p+16*(h*h))) := by
  have x := square p
  have l := ((natural 207).mul x).add ((natural 208).mul large)
  have r := ((natural 16).mul (square h)).mul
    (((natural 23).mul x).add ((natural 32).mul large))
  have r' := r.add ((natural 3).mul (x.mul x))
  convert (x.mul x).mul (l.mul r') using 1
  unfold margin
  ring

theorem high_step (hp : Γ ⊢[PRAAx] positive (sq p))
    (large : Γ ⊢[PRAAx] rationalLE (sq p) (sq h)) :
    Γ ⊢[PRAAx] rotation (highCos h p) (highSin h p) ⋏ shrinks h p (highCos h p) (highSin h p) := by
  have hd := denom_positive h hp
  refine .andI (normalized_rotation hd ?_) (normalized_shrinks h p hd ?_)
  · ipra_scalar_norm [base,sq,denom]
    ring
  · have le := nonnegDiff large
    ipra_scalar_norm [base,sq,denom] at le ⊢
    exact high_margin _ _ le

#print axioms subst_base
#print axioms subst_denom
#print axioms subst_highCos
#print axioms subst_highSin
#print axioms denom_positive
#print axioms high_margin
#print axioms high_step

end LeanProofs.IPRA.Analysis.RationalJacobi
