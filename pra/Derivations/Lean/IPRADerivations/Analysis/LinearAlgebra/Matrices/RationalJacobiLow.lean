import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalJacobiNormalization

/-! # Jacobi rotation for a small diagonal difference

For |h| ≤ |p| use 3/5 and ±4/5 with the sign opposite that of hp.
When hp ≥ 0 the product hp dominates h². A certificate for this fact
uses (p − h)² and p² − h², multiplied by hp. Negating h handles the
other sign. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000

namespace LeanProofs.IPRA.Analysis.RationalJacobi

open_ipra
open RationalArgmin (rationalLE)
open RationalArithmetic (multiply negative)
open RationalDivision (positive divide)
open RationalGaussianEmbedding (scalarZero)
open RationalSignedInteger (natCode)
open RationalScalarRing

variable {n : ℕ} {Γ : List (Fm PTm n)} {h p : PTm n}

def lowCos : PTm n := divide (natCode (num 3)) (natCode (num 5))
def lowPlus : PTm n := divide (natCode (num 4)) (natCode (num 5))
def lowMinus : PTm n := divide (negative (natCode (num 4))) (natCode (num 5))

ipra_subst lowCos
ipra_subst lowPlus
ipra_subst lowMinus

theorem low_margin (h p : Scalar Γ) (hp : Pos (p*p)) (small : NN (p*p-h*h)) (sign : NN (h*p)) :
    NN (margin h p 3 (-4) 5) := by
  have prod : NN (h*p-h*h) := by
    apply (hp.add hp.nonneg).cancel
    convert sign.mul ((square (p-h)).add small) using 1
    ring
  have base := ((natural 429).mul (square p)).add ((natural 96).mul (square h))
  convert base.add ((natural 672).mul prod) using 1
  unfold margin
  ring

theorem five_positive : Γ ⊢[PRAAx] positive (natCode (num 5) : PTm n) :=
  RationalRepresentationOrder.positive_natCode_of_pos (Common.one_le_succ (num 4))

theorem minus_step (hp : Γ ⊢[PRAAx] positive (sq p))
    (small : Γ ⊢[PRAAx] rationalLE (sq h) (sq p))
    (sign : Γ ⊢[PRAAx] rationalLE scalarZero (multiply h p)) :
    Γ ⊢[PRAAx] rotation lowCos lowMinus ⋏ shrinks h p lowCos lowMinus := by
  refine .andI (normalized_rotation five_positive ?_) (normalized_shrinks h p five_positive ?_)
  · ipra_scalar_norm
    ring
  · have x := pos hp
    have y := nonnegDiff small
    have z := nonneg sign
    ipra_scalar_norm [sq] at x y z ⊢
    exact low_margin _ _ x y z

theorem plus_step (hp : Γ ⊢[PRAAx] positive (sq p))
    (small : Γ ⊢[PRAAx] rationalLE (sq h) (sq p))
    (sign : Γ ⊢[PRAAx] rationalLE (multiply h p) scalarZero) :
    Γ ⊢[PRAAx] rotation lowCos lowPlus ⋏ shrinks h p lowCos lowPlus := by
  refine .andI (normalized_rotation five_positive ?_) (normalized_shrinks h p five_positive ?_)
  · ipra_scalar_norm
    ring
  · have x := pos hp
    have y := nonnegDiff small
    have z := nonnegDiff sign
    ipra_scalar_norm [sq] at x y z ⊢
    have y' : NN (value Γ p * value Γ p - (-value Γ h)*(-value Γ h)) := by
      convert y using 1
      ring
    have z' : NN ((-value Γ h)*value Γ p) := by
      convert z using 1
      ring
    convert low_margin _ _ x y' z' using 1
    unfold margin
    ring

#print axioms subst_lowCos
#print axioms subst_lowPlus
#print axioms subst_lowMinus
#print axioms low_margin
#print axioms five_positive
#print axioms minus_step
#print axioms plus_step

end LeanProofs.IPRA.Analysis.RationalJacobi
