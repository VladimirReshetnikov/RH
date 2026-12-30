import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalFrameRestriction
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMeasuredLattice
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalRestrictionProduct

/-! # Volume and the order of a frame determinant

The Gram determinant of WᵀV in a new basis Y has three contributions.
They are the order of the frame action T, the original volume of V
and twice the order of the basis change. The size used for Y may be
a different expression for the same dimension. -/

set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.RationalFrameRestriction

open_ipra

open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open GaussianRationalRowIndependence (transpose)
open RationalDeterminantGramMatrix (gramMatrix subst_gramMatrix gram_matrix_value)
open RationalDeterminantValuation (det_val_of_matEq det_val_mul_right)
open RationalFullRankSolver (fullColumns)
open RationalLocalOptimalCarry (clearCost_transpose)
open RationalLocalClearing (gram_nonzero clearCost det_floor_of_factors)
open RationalMatrixAlgebra
open RationalMeasuredLattice (gram)
open RationalPrimeValuation (nonzero subst_nonzero value subst_value)
open RationalScalarDeterminantGaussianEmbedding (determinant subst_determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p W V T Y m b k d : PTm n}

theorem volume_order (hp : Γ ⊢[PRAAx] prime p) (hv : Γ ⊢[PRAAx] fullColumns V m k)
    (act : Γ ⊢[PRAAx] matEq (matMul V T m k k)
      (matMul W (matMul (transpose W m b) V b m k) m b k) m k)
    (nz : Γ ⊢[PRAAx] nonzero (determinant T k))
    (dim : Γ ⊢[PRAAx] k ≐ d) (hy : Γ ⊢[PRAAx] nonzero (determinant Y d)) :
    let G := gram (matMul (transpose W m b) V b m k) b k
    let H := gram V m k
    Γ ⊢[PRAAx] ZT.eq (value p (determinant (gramMatrix G Y d) d))
      (value p (determinant T k) + value p (determinant H k) +
        ZT.ofNat two * value p (determinant Y d)) := by
  intro G H
  ipra_rw [← dim] at hy using [subst_nonzero,subst_determinant]
  ipra_rw [← dim] using [ZT.subst_eq,ZT.subst_add,ZT.subst_mul,subst_value,subst_determinant,
    subst_gramMatrix]
  have mul := det_val_mul_right hp (gram_nonzero hv) nz
  have g := det_val_of_matEq hp (gram_mul_action act) mul.andE₁
  have y := gram_matrix_value p G Y k hp g.andE₁ hy
  change Γ ⊢[PRAAx] ZT.eq (value p (determinant (gramMatrix G Y k) k))
    (value p (determinant T k) + value p (determinant H k) +
      ZT.ofNat two * value p (determinant Y k))
  ipra_zlc [H,G,gram] y.andE₂ + g.andE₂ + mul.andE₂

theorem volume_bound {target gain cost : ZT n} {y : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hv : Γ ⊢[PRAAx] fullColumns V m k)
    (act : Γ ⊢[PRAAx] matEq (matMul V T m k k)
      (matMul W (matMul (transpose W m b) V b m k) m b k) m k)
    (nz : Γ ⊢[PRAAx] nonzero (determinant T k))
    (dim : Γ ⊢[PRAAx] k ≐ d) (hy : Γ ⊢[PRAAx] nonzero (determinant Y d))
    (low : Γ ⊢[PRAAx] zle gain (value p (determinant T k) + cost))
    (paid : Γ ⊢[PRAAx] zle (target + cost)
      (value p (determinant (gram V m k) k) + ZT.ofNat two * value p (determinant Y d) +
        value p y + gain)) :
    let G := gram (matMul (transpose W m b) V b m k) b k
    Γ ⊢[PRAAx] zle target (value p (determinant (gramMatrix G Y d) d) + value p y) := by
  have shift := volume_order hp hv act nz dim hy
  dsimp only at shift ⊢
  ipra_zle zsl low + zsl paid with ZT.toZ_eq shift

theorem frame_floor (hp : Γ ⊢[PRAAx] prime p) (hv : Γ ⊢[PRAAx] fullColumns V m k)
    (act : Γ ⊢[PRAAx] matEq (matMul V T m k k)
      (matMul W (matMul (transpose W m b) V b m k) m b k) m k)
    (nz : Γ ⊢[PRAAx] nonzero (determinant T k)) :
    Γ ⊢[PRAAx] zle (-ZT.ofNat (two * clearCost p W m b)) (value p (determinant T k)) := by
  have low := det_floor_of_factors hp hv act nz
  ipra_zle zsl low with -natEq (clearCost_transpose p W m b hp)

#print axioms volume_order
#print axioms volume_bound
#print axioms frame_floor

end LeanProofs.IPRA.Analysis.RationalFrameRestriction
