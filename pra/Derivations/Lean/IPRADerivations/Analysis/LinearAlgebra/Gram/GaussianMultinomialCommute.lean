import IPRADerivations.Analysis.LinearAlgebra.Gram.GaussianReproducingKernel
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianMultinomialWeights
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianVandermondeSolve

/-! # Commutation from the multinomial kernel on a Vandermonde grid

The complementary weights need only reproduce the columns of B*.
Solving on the integer power grid supplies the intermediate matrix
for the reproducing kernel argument, with no rank condition on B. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.Analysis.GaussianReproducingKernel

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open GaussianMultinomialWeights (kernel fock kernel_self fock_self factorial_real factorial_ne_zero)
open GaussianRationalNaturalScale (naturalPoint)
open GaussianRationalRightMapRank (rightMap)
open GaussianVandermondeSolve (matrix solution solve_product)
open Products (fact)
open SpreadCodedMatrixAlgebra (matScale same_refl)
open SpreadMatrixTrace (same subst_same pre chain)
open SpreadOrthogonalProjector (adjoint)

variable {n : ℕ} {Γ : List (Fm PTm n)} {T N t m b B A Z Z' : PTm n}

theorem multinomial_commute
    (weights : Γ ⊢[PRAAx] same
      (rightMap (kernel T N t m) (rightMap (fock T N t m) (adjoint B b m) m m b) m m b)
      (matScale (naturalPoint (fact t)) (adjoint B b m) m b) m b)
    (hk : Γ ⊢[PRAAx] same (cross (kernel T N t m) (matrix m) Z m m)
      (cross (kernel T N t m) Z' (matrix m) m m) m m)
    (hz : Γ ⊢[PRAAx] same (rightMap A (rightMap B (matrix m) b m m) b b m)
      (rightMap B Z b m m) b m)
    (hz' : Γ ⊢[PRAAx] same (rightMap (adjoint A b b) (rightMap B (matrix m) b m m) b b m)
      (rightMap B Z' b m m) b m) :
    Γ ⊢[PRAAx] same (rightMap A (rowGram B (fock T N t m) b m) b b b)
      (rightMap (rowGram B (fock T N t m) b m) A b b b) b b := by
  let X := rightMap (fock T N t m) (adjoint B b m) m m b
  have hw : Γ ⊢[PRAAx] same (rightMap (matrix m) (solution X m b) m m b) X m b := by
    unfold X
    ipra_rw [solve_product] using [subst_same]
    exact same_refl _ _ _
  exact commute hw (chain (pre _ _ hw) weights) hk hz hz'
    (kernel_self _ _ _ _) (fock_self _ _ _ _) (factorial_real t) (factorial_ne_zero t)

#print axioms multinomial_commute

end LeanProofs.IPRA.Analysis.GaussianReproducingKernel
