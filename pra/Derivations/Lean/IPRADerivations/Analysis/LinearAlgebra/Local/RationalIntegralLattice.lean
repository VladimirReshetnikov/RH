import IPRADerivations.Analysis.LinearAlgebra.Local.RationalRowTransport
import IPRADerivations.Core.LogicTactics

/-! # Matrices preserving some full local lattice

An integral matrix in an unspecified rational basis still has integral
determinant. Rectangular intertwining data supply such a basis through
the local row lattice.
-/

set_option autoImplicit false
set_option maxHeartbeats 360000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalLocalLattice

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open RationalArgmin (rationalEq)
open RationalDeterminantPrimeIntegral (integral subst_integral determinant_integral)
open RationalDivision (rationalEq_symm)
open RationalFullRankSolver (fullColumns subst_fullColumns leftInverse subst_leftInverse
  left_inverse full_of_left_inverse)
open RationalIndependentColumns (right_of_equal_width)
open RationalMatrixAlgebra
open RationalScalarDeterminantGaussianEmbedding (determinant subst_determinant determinant_well_formed)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p B A X D L m : PTm n}

def conjugate (B X m : PTm n) := matMul (matMul B X m m m) (leftInverse B m m) m m m

def integralInLattice (p X m : PTm n) :=
  Fm.ex (fullColumns (var 0) (Syn.shift m) (Syn.shift m) ⋏
    integralRect (Syn.shift p) (conjugate (var 0) (Syn.shift X) (Syn.shift m)) (Syn.shift m) (Syn.shift m))

ipra_subst conjugate [subst_matMul,subst_leftInverse]
ipra_subst integralInLattice [Syn.shift_subst,Syn.subst_shift,subst_fullColumns,
  subst_integralRect,subst_conjugate]

theorem determinant_conjugate (X : PTm n) (rank : Γ ⊢[PRAAx] fullColumns B m m) :
    Γ ⊢[PRAAx] rationalEq (determinant (conjugate B X m) m) (determinant X m) :=
  determinant_conj_inv B _ X m (right_of_equal_width (.eqRefl m) (left_inverse B m m rank))

theorem lattice_of_conjugate (rank : Γ ⊢[PRAAx] fullColumns B m m)
    (h : Γ ⊢[PRAAx] integralRect p (conjugate B X m) m m) :
    Γ ⊢[PRAAx] integralInLattice p X m := by
  refine .exI B ?_
  simpa only [Fm.subst_and,subst_fullColumns,subst_integralRect,subst_conjugate,Syn.subst_var,
    Syn.inst_zero,Syn.subst_inst_shift] using Prf.andI rank h

theorem lattice_of_transport (hp : Γ ⊢[PRAAx] prime p)
    (rank : Γ ⊢[PRAAx] fullColumns A L m)
    (act : Γ ⊢[PRAAx] matEq (matMul A X L m m) (matMul D A L L m) L m)
    (h : Γ ⊢[PRAAx] integralRect p D L L) :
    Γ ⊢[PRAAx] integralInLattice p X m :=
  lattice_of_conjugate (X := X) (row_basis_full hp rank) (row_transport hp rank rank act h)

theorem lattice_of_integral (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] integralRect p X m m) :
    Γ ⊢[PRAAx] integralInLattice p X m :=
  lattice_of_transport (A := identityMat m) hp (full_of_left_inverse (matMul_id_left _ _ _))
    (matEq_trans (matMul_id_left X m m) (matEq_symm (matMul_id_right X m m))) h

theorem lattice_integral_det (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] integralInLattice p X m) :
    Γ ⊢[PRAAx] integral p (determinant X m) := by
  unfold integralInLattice at h
  ipra_obtain w := h with [hp] using [subst_prime,subst_fullColumns,subst_integralRect,
    subst_conjugate,subst_integral,subst_determinant]
  exact integral_of_rationalEq hp (determinant_well_formed _ _)
    (rationalEq_symm (determinant_conjugate _ w.andE₁))
    (determinant_integral _ _ _ hp (integralMatrix_of_integralRect w.andE₂))

#print axioms lattice_of_transport
#print axioms lattice_of_integral
#print axioms lattice_integral_det

end LeanProofs.IPRA.Analysis.RationalLocalLattice
