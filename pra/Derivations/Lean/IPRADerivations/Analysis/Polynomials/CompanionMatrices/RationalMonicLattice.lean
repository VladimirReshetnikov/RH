import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalIntegralMultiplicationMatrix
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIntegralLattice

/-! # Integrality of a residue in an arbitrary rational basis

The power basis need not be a basis of the maximal local order.
Any full lattice preserved by multiplication gives the norm test.
-/

set_option autoImplicit false
set_option maxHeartbeats 320000
set_option maxRecDepth 10000

namespace LeanProofs.IPRA.Analysis.RationalMonicLattice

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open GaussianPolynomialMonicCompanion (rowShape)
open RationalDeterminantPrimeIntegral (integral)
open RationalFullRankSolver (fullColumns)
open RationalIntegralCompanion (rows)
open RationalLocalLattice (integralInLattice subst_integralInLattice lattice_integral_det)
open RationalMatrixAlgebra
open RationalMonicScalarNorm (norm multiplicationMatrix subst_multiplicationMatrix)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p F A B D L m : PTm n}

def lattice (p F A m : PTm n) := integralInLattice p (multiplicationMatrix F A m) m

ipra_subst lattice [subst_integralInLattice,subst_multiplicationMatrix]

theorem lattice_of_rows (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (hf : Γ ⊢[PRAAx] rowShape F m zero) (ha : Γ ⊢[PRAAx] rowShape A m zero)
    (f : Γ ⊢[PRAAx] rows p F m) (a : Γ ⊢[PRAAx] rows p A m) :
    Γ ⊢[PRAAx] lattice p F A m :=
  RationalLocalLattice.lattice_of_integral hp (integralRect_of_integralMatrix
    (RationalIntegralMultiplicationMatrix.matrix p F A m hp hm hf ha f a))

theorem lattice_of_transport (hp : Γ ⊢[PRAAx] prime p)
    (rank : Γ ⊢[PRAAx] fullColumns B L m)
    (act : Γ ⊢[PRAAx] matEq (matMul B (multiplicationMatrix F A m) L m m)
      (matMul D B L L m) L m)
    (h : Γ ⊢[PRAAx] integralRect p D L L) :
    Γ ⊢[PRAAx] lattice p F A m :=
  RationalLocalLattice.lattice_of_transport hp rank act h

theorem integral_norm (hp : Γ ⊢[PRAAx] prime p) (a : Γ ⊢[PRAAx] lattice p F A m) :
    Γ ⊢[PRAAx] integral p (norm F A m) :=
  lattice_integral_det hp a

#print axioms lattice_of_rows
#print axioms lattice_of_transport
#print axioms integral_norm

end LeanProofs.IPRA.Analysis.RationalMonicLattice
