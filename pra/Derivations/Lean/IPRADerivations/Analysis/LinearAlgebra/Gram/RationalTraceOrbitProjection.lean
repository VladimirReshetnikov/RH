import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceOrbitColumns

/-! # A rank-one congruence from divisibility by a cyclic difference -/

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph

open_ipra


open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open RationalArgmin (subst_rationalEq)
open RationalCyclicAction (power subst_power orbit_integral diff_apply subst_difference)
open RationalDivision (rationalEq_of_eq)
open RationalLocalDefect (integralRect_subMat)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub subst_matSub matSub_congr_matEq matMul_sub_left
  matMul_sub_right)
open RationalMatrixValuation
open RationalPrimeSumFloor (subst_atLeast)
open RationalRowSampling (ones subst_ones)
open RationalStarAlgebraTraceForm (stdCol subst_stdCol matMul_stdCol colOfMat_at subst_colOfMat)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p U S h i j : PTm n}

theorem column_divisible (hp : Γ ⊢[PRAAx] prime p)
    (u : Γ ⊢[PRAAx] integralRect p U h h) (cols : Γ ⊢[PRAAx] cyclicColumns U h)
    (st : Γ ⊢[PRAAx] primeMultiple p S (RationalCyclicAction.difference U h) h)
    (hj : Γ ⊢[PRAAx] lt j h) :
    Γ ⊢[PRAAx] bound p (matMul (matSub (matMul S (collapse h) h h h) S h h)
      (stdCol h j) h h one) h one (ZT.ofNat one) := by
  have hh := lt_of_le_of_lt (zero_le _) hj
  have base : Γ ⊢[PRAAx] integralRect p (stdCol h zero) h one := by
    refine integralRect_subMat _ _ _ _ _ _ _ _ ?_ ?_ (integralRect_identityMat p h hp)
    · ipra_le!
    · ipra_le! with [hh]
  have w := integralRect_matMul _ _ _ _ _ _ hp (orbit_integral p U h j hp u) base
  refine of_equal hp (column_identity S cols hj) (of_equal hp ?_ (prime_bound hp st w))
  exact matMul_congr_right _ _ _ _ (matEq_trans
    (matMul_congr_left _ _ _ _ (matEq_symm (geometric_difference U h j))) (matMul_assoc _ _ _ _ _ _ _))

theorem orbit_projection (hp : Γ ⊢[PRAAx] prime p)
    (u : Γ ⊢[PRAAx] integralRect p U h h) (cols : Γ ⊢[PRAAx] cyclicColumns U h)
    (st : Γ ⊢[PRAAx] primeMultiple p S (RationalCyclicAction.difference U h) h) :
    Γ ⊢[PRAAx] bound p (matSub S (matMul S (collapse h) h h h) h h) h h (ZT.ofNat one) := by
  apply reverse_difference hp
  unfold bound boundRow
  ipra_enter [hi,hj] with [hp,u,cols,st] using [subst_prime,subst_integralRect,subst_cyclicColumns,
    subst_primeMultiple,subst_difference,subst_atLeast,subst_cell,subst_matSub,subst_matMul,subst_collapse]
  have b := of_equal hp (matEq_symm (matMul_stdCol _ _ _ _ hj)) (column_divisible hp u cols st hj)
  exact RationalPrimeSumFloor.floor_of_equal _ _ _ _ hp
    (rationalEq_of_eq (colOfMat_at _ _ _ _ hi).eqSymm) (cell_bound b hi (le_refl one))

#print axioms column_divisible
#print axioms orbit_projection

end LeanProofs.IPRA.Analysis.RationalMetricGraph
