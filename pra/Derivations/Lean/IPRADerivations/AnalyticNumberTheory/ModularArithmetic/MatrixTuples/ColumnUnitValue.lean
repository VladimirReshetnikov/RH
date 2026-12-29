import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnUnitDensity

/-! # The regular multiplicity cancels on invertible inputs

The normalized tuple function returns the original scalar on a
packed unit and zero on every singular input. This cancellation
is pointwise and does not require conjugation invariance. -/

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 17500

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames

open_ipra


open LeanProofs.IPRA.Analysis
open PackedRectangle (size frameTest frameTest_cases subst_frameTest)
open RationalAlgebra (multiply_commutative)
open RationalArgmin (rationalEq subst_rationalEq)
open RationalArithmetic (subst_multiply)
open RationalDivision (multiply_divide_cancel rationalEq_of_eq rationalEq_recode
  rationalEq_trans rationalEq_refl subst_divide)
open RationalGaussianEmbedding (scalarZero subst_scalarZero)
open RationalMatrixAlgebra (condVal subst_condVal condVal_zero condVal_one)
open RationalNaturalScaling (nat_nonzero)
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded hiding size

variable {n : ℕ} {Γ : List (Fm PTm n)} {p m X : PTm n}

def unitValue (D : PTm 2) (p m x X : PTm n) :=
  condVal (frameTest p m m X) (inst2 D X x) scalarZero

ipra_subst unitValue [subst_condVal,subst_frameTest,subst_inst2,subst_scalarZero]

theorem tupleMass_density (D : PTm 2) (x : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hm : Γ ⊢[PRAAx] le one m) (hx : Γ ⊢[PRAAx] lt X (size p m m)) :
    Γ ⊢[PRAAx] rationalEq (tupleMass (unitDensity D) p m (densityArgs p m x) X)
      (unitValue D p m x X) := by
  unfold tupleMass unitValue
  ipra_cases (frameTest_cases p m m X) as [bad,good] with [hp,hm,hx]
  · ipra_rw* [condVal_zero bad] using [subst_rationalEq]
    exact rationalEq_refl _
  ipra_rw* [condVal_one good] using [subst_rationalEq]
  ipra_rw [unitDensity_at,(frameTuple_read_modular hp hm hx good).andE₂]
    using [subst_rationalEq,subst_multiply,subst_divide,subst_inst2]
  have hn := nat_nonzero _ (Tuple.total_pos m one hp)
  exact rationalEq_trans (rationalEq_of_eq ((multiply_commutative _ _).eqTrans
    (multiply_divide_cancel _ _ hn))) (rationalEq_recode _)

#print axioms tupleMass_density

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames
