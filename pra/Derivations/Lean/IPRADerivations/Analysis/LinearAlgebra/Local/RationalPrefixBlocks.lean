import IPRADerivations.Analysis.LinearAlgebra.Local.RationalFlatComparison
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalFlatLattice

/-! # Counting a size prefix by lattice counts over the class list

Use one summand for every candidate address. Multiplication by the
class bit suppresses the contribution at each unused address. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open RationalGaugeMinimum (balanceBound)
open RationalBlockTriangular (zeroMat)

variable {Γ : List (Fm PTm 1)} {E e d D v t : PTm 1}

theorem prefix_blocks (ord : Γ ⊢[PRAAx] orderData E e d D)
    (ht : Γ ⊢[PRAAx] le t v) :
    Γ ⊢[PRAAx] rowTotal E e d D v t ≐
      ap2 (sumF flatBlock) (classLimit d D) (flatBlockData E e d D t) :=
  (prefix_flat ord ht).eqTrans (flatTotal_blocks _ _ _ _ _)

theorem class_contribution (t i : PTm 1) (ord : Γ ⊢[PRAAx] orderData E e d D) :
    Γ ⊢[PRAAx] inst2 flatBlock i (flatBlockData E e d D t) ≐
      classBit E e d D i *
        rescaledCount E e d D (balanceBound d D e) t (classBasis d D i) (zeroMat d one) := by
  ipra_rcases classBit_cases E e d D i as off | on with [ord]
  · exact (flatBlock_inactive t off).eqTrans (mul_eq_zero_of_left off).eqSymm
  · exact (flatBlock_active t ord on).eqTrans (mul_eq_of_left_one on).eqSymm

#print axioms prefix_blocks
#print axioms class_contribution

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
