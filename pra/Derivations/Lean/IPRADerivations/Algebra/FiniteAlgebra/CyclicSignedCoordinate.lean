import IPRADerivations.Algebra.FiniteAlgebra.CyclicRingCoordinates
import IPRADerivations.Algebra.FiniteAlgebra.CyclicRingPowers

/-! # Vanishing cyclic coordinates under scalar powers

A vanishing coordinate of A times X stays zero after scaling A or
multiplying it by any internal power of a scalar multiple of the unit.
In particular this covers powers of the negative unit. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 11000

namespace LeanProofs.IPRA.Algebra.FiniteAlgebra.CyclicRing

open_ipra
open LeanProofs.IPRA.Analysis
open CyclicBinomial (coord subst_coord coord_comm)
open RationalAlgebra (multiply_congr)
open RationalDivision (multiply_zero_right)
open RationalGaussianEmbedding (scalarZero subst_scalarZero)

variable {n : ℕ} {Γ : List (Fm PTm n)} {d A X c : PTm n}

theorem coord_scale_zero (r : PTm n) (hc : Γ ⊢[PRAAx] lt c d)
    (h : Γ ⊢[PRAAx] coord d A X c ≐ scalarZero) :
    Γ ⊢[PRAAx] coord d (rationalScale d r A) X c ≐ scalarZero :=
  ipra_chain [coord_comm _ _ hc, rational_coordinate_scale_right (cyclicTensor d) d r X A c,
    multiply_congr (.eqRefl r) ((coord_comm X A hc).eqTrans h), multiply_zero_right r]

private theorem coord_scalar_factor_zero (r : PTm n) (hc : Γ ⊢[PRAAx] lt c d)
    (h : Γ ⊢[PRAAx] coord d A X c ≐ scalarZero) :
    Γ ⊢[PRAAx] coord d (times d A (rationalScale d r (rationalBasis d zero))) X c ≐ scalarZero := by
  have e : Γ ⊢[PRAAx] coord d (times d A X) (rationalBasis d zero) c ≐ scalarZero := by
    refine (coord_eq hc ?_).eqTrans h
    rw [of_times,of_one,_root_.mul_one]
  exact ipra_chain [coord_swap A _ X hc,
    rational_coordinate_scale_right (cyclicTensor d) d r (times d A X) (rationalBasis d zero) c,
    multiply_congr (.eqRefl r) e, multiply_zero_right r]

theorem coord_scalar_power_zero (r k : PTm n) (hc : Γ ⊢[PRAAx] lt c d)
    (h : Γ ⊢[PRAAx] coord d A X c ≐ scalarZero) :
    Γ ⊢[PRAAx] coord d (times d A (power d (rationalScale d r (rationalBasis d zero)) k)) X c
      ≐ scalarZero := by
  ipra_induct k using [subst_coord,subst_times,subst_power,subst_rationalScale,
    subst_rationalBasis,subst_scalarZero]
  · refine (coord_eq hc ?_).eqTrans h
    rw [of_times,of_power_zero,_root_.mul_one]
  · ipra_step [ih] with [hc] using [subst_coord,subst_times,subst_power,subst_rationalScale,
      subst_rationalBasis,subst_scalarZero]
    refine (coord_eq hc ?_).eqTrans (coord_scalar_factor_zero (Syn.shift r) hc ih)
    simp only [Syn.shift,of_times,of_power_succ,_root_.mul_assoc]

#print axioms coord_scale_zero
#print axioms coord_scalar_power_zero

end LeanProofs.IPRA.Algebra.FiniteAlgebra.CyclicRing
