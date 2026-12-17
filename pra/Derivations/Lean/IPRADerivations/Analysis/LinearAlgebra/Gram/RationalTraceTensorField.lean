import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceTensorDescent
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceOrderField

/-! # Field descent for trace orders with a standard first unit -/

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph

open_ipra

open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalArgmin (subst_rationalEq)
open GaussianPolynomialDeterminantTerms (subst_cell)
open RationalBlockAlgebraDeterminant (isRatField)
open RationalDivision (rationalEq_of_eq)
open RationalMatrixAlgebra
open RationalStarAlgebraTraceForm (stdCol matMul_stdCol colOfMat_at subst_colOfMat)
open private lt_one_eq_zero from
  IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalStarAlgebraTraceForm

variable {n : ℕ} {Γ : List (Fm PTm n)} {h p : PTm n}

theorem first_retraction (hh : Γ ⊢[PRAAx] le one h) :
    Γ ⊢[PRAAx] matEq (matMul (identityMat h) (stdCol h zero) one h one) (identityMat one) one one := by
  refine matEq_trans (matMul_stdCol _ _ _ _ hh) ?_
  unfold matEq matEqRow
  ipra_enter [hi,hj] with [hh] using [subst_cell,subst_colOfMat,subst_identityMat,subst_rationalEq]
  ipra_rw [lt_one_eq_zero hi,lt_one_eq_zero hj] using [subst_rationalEq,subst_cell]
  exact rationalEq_of_eq ((colOfMat_at _ _ _ _ (le_refl one)).eqTrans
    ((identityMat_diag _ _ _ hh hh (.eqRefl _)).eqTrans
      (identityMat_diag _ _ _ (le_refl one) (le_refl one) (.eqRefl _)).eqSymm))

namespace TraceOrder

variable {A B : TraceOrder n}

def field (A : TraceOrder n) := isRatField A.E A.a A.dim

def residues (A B : TraceOrder n) (p : PTm n) :=
  allResidues p A.E B.E A.a B.a A.dim B.dim

theorem tensor_field (hp : Γ ⊢[PRAAx] prime p)
    (s : Γ ⊢[PRAAx] A.valid) (t : Γ ⊢[PRAAx] B.valid)
    (unit : A.a = stdCol A.dim zero) (f : Γ ⊢[PRAAx] B.field)
    (localData : Γ ⊢[PRAAx] A.residues B p) :
    Γ ⊢[PRAAx] (A.tensor B).field := by
  have inv := first_retraction s.andE₁
  rw [← unit] at inv
  have pos := Common.one_le_mul A.dim B.dim s.andE₁ t.andE₁
  have conn := connected_tensor hp pos s.andE₂.andE₁.andE₁ f inv localData
  exact field_of_order (tensor_valid s t) conn

#print axioms first_retraction
#print axioms tensor_field

end TraceOrder

end LeanProofs.IPRA.Analysis.RationalMetricGraph
