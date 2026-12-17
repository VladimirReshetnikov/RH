import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalActionOrigin
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRegularUnit

/-! # Complementary idempotents in the regular representation

The weighted operator in the moment test is complementary to the
desired one. Take its complement in the regular representation too,
using the very same coefficient function on both sides. -/

set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 11000

namespace LeanProofs.IPRA.Analysis

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Simultaneous
  (args total)
open GaussianPolynomialDeterminantTerms (subst_cell)
open RationalArgmin (subst_rationalEq)
open RationalDivision (rationalEq_of_eq rationalEq_subtract_congr subtract_congr subst_subtract)
open RationalIndependentColumns (idempotent complement complement_idempotent)
open RationalMatrixAlgebra
open RationalMatrixAverages (delta difference difference_at)
open RationalMatrixTraceAndProjectors (matSub subst_matSub matSub_congr_matEq matSub_at)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q p d f N u w : PTm n} {c e : PTm 2}

theorem RationalIndependentColumns.idempotent_congr {A B m : PTm n}
    (eq : Γ ⊢[PRAAx] matEq A B m m) (h : Γ ⊢[PRAAx] idempotent A m) :
    Γ ⊢[PRAAx] idempotent B m :=
  matEq_trans (matMul_congr_left B m m m (matEq_symm eq))
    (matEq_trans (matMul_congr_right A m m m (matEq_symm eq)) (matEq_trans h eq))

namespace RationalProjectedEnergy

namespace Regular

theorem central_difference (hc : Γ ⊢[PRAAx] central c N u w)
    (he : Γ ⊢[PRAAx] central e N u w) :
    Γ ⊢[PRAAx] central (difference c e) N u w := by
  unfold central centralRow
  ipra_enter [hi,hj] with [hc,he] using [subst_rationalEq,subst_inst2,subst_pairT,subst_central]
  simp only [inst2,difference,subst_subtract]
  exact rationalEq_subtract_congr (central_at hc hi hj) (central_at he hi hj)

theorem kernel_difference (c e : PTm 2) (N u w : PTm n) :
    Γ ⊢[PRAAx] matEq (centralKernel (difference c e) N u w)
      (matSub (centralKernel c N u w) (centralKernel e N u w) N N) N N := by
  unfold matEq matEqRow
  ipra_enter [hi,hj] using [subst_matSub,subst_rationalEq,subst_cell,subst_centralKernel]
  refine rationalEq_of_eq ((centralKernel_at _ _ _ hi hj).eqTrans ?_)
  exact (difference_at c e _ _).eqTrans ((subtract_congr (centralKernel_at _ _ _ hi hj).eqSymm
    (centralKernel_at _ _ _ hi hj).eqSymm).eqTrans (matSub_at _ _ _ _ _ _ hi hj).eqSymm)

end Regular

open Regular (centralKernel centralKernel_delta kernel_difference)

namespace ProjectionData

def kernelModel (D : ProjectionData n) (N u : PTm n) :=
  matEq D.regular (centralKernel D.coeff N u D.coeffArg) N N

theorem good_idempotent {D : ProjectionData n} {U : PTm 2} {G H E X m s b x : PTm n}
    (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (model : Γ ⊢[PRAAx] D.kernelModel (total q p d f) (args q p d f))
    (test : Γ ⊢[PRAAx] D.estimates U G H E X m s b (total q p d f) x) :
    let N := total q p d f
    Γ ⊢[PRAAx] idempotent (centralKernel (difference delta D.coeff) N (args q p d f) D.coeffArg) N := by
  intro N
  have idem : Γ ⊢[PRAAx] idempotent D.regular N := test.andE₂.andE₂.andE₂.andE₂.andE₁
  refine RationalIndependentColumns.idempotent_congr (matEq_symm ?_) (complement_idempotent idem)
  exact matEq_trans (kernel_difference _ _ _ _ _)
    (matSub_congr_matEq (centralKernel_delta d f _ hq hp) (matEq_symm model))

#print axioms RationalIndependentColumns.idempotent_congr
#print axioms Regular.central_difference
#print axioms Regular.kernel_difference
#print axioms good_idempotent

end ProjectionData

end RationalProjectedEnergy

end LeanProofs.IPRA.Analysis
