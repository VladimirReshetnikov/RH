import IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalDeterminantUpdate
import IPRADerivations.Analysis.RationalArithmetic.FiniteProducts.Estimates.RationalAffineSteps

/-! # Determinants along a chain of approximate matrix products

Only the matrices S and scalar budgets c, a, e need to be given by
uniform terms. Each step may use its own witness L for S' ≈ L S,
entry bound B and tolerance P/Q. No sequence of witnesses is needed. -/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.Analysis.RationalDeterminantVariation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open GaussianCharacteristicSensitivity (sensitivity)
open GaussianEuclideanDistanceName (fraction fraction_order)
open GaussianRationalL1 (scalarAbs subst_scalarAbs)
open RationalAbsoluteProduct (abs_nonnegative)
open RationalAffineEstimate (step bound_of_steps)
open RationalArgmin (rationalLE reflexive transitive)
open RationalArithmetic (add multiply)
open RationalEmbeddedLength (entries)
open RationalFiniteProduct (product)
open RationalFiniteSum (sum)
open RationalGaussianEmbedding (scalarOne)
open RationalMatrixAlgebra (matMul)
open RationalMatrixMagnitude (error)
open RationalOrderLaws (rationalLE_add_nonneg)
open RationalScalarDeterminantGaussianEmbedding (determinant subst_determinant)

def link (D : PRAModel) (x : D.V) (S T N c a e : PTm 1) : Prop :=
  ∃ L B P Q : PTm 1,
    le one Q ∈ theory D x ∧ entries T N N B ∈ theory D x ∧
    entries (matMul L S N N N) N N B ∈ theory D x ∧
    error T (matMul L S N N N) N N (fraction P Q) ∈ theory D x ∧
    rationalLE (scalarAbs (determinant L N)) c ∈ theory D x ∧
    rationalLE c a ∈ theory D x ∧ rationalLE scalarOne a ∈ theory D x ∧
    rationalLE (fraction (sensitivity N B * P) Q) e ∈ theory D x

variable {D : PRAModel} {x : D.V}

theorem link.step_bound {S T N c a e : PTm 1} (h : link D x S T N c a e) :
    step (scalarAbs (determinant S N)) (scalarAbs (determinant T N)) c a e ∈ theory D x := by
  obtain ⟨L,B,P,Q,hQ,hT,hL,close,hc,ha,unit,he⟩ := h
  ipra_derive [hQ,hT,hL,close,hc,ha,unit,he]
  have pos := fraction_order zero one (sensitivity N B * P) Q (le_refl one) hQ (by ipra_le!)
  refine .andI (transitive (abs_nonnegative _) hc) (.andI ha (.andI unit (.andI (transitive pos he) ?_)))
  exact transitive (update hQ hT hL close hc) (rationalLE_add_nonneg (reflexive _) he)

private def magnitude (S : PTm 2) (N : PTm 1) : PTm 2 :=
  scalarAbs (determinant S (inst1 N (var 1)))

private theorem magnitude_at (S : PTm 2) (N i y : PTm 1) :
    inst2 (magnitude S N) i y = scalarAbs (determinant (inst2 S i y) (inst1 N y)) := by
  simp only [magnitude,inst2,subst_scalarAbs,subst_determinant,subst_inst1,Syn.subst_var,
    Matrix.cons_val_one,Matrix.cons_val_zero]

theorem chain {S C A E : PTm 2} {N J y : PTm 1}
    (links : ∀ i, lt i J ∈ theory D x →
      link D x (inst2 S i y) (inst2 S (succ i) y) (inst1 N y)
        (inst2 C i y) (inst2 A i y) (inst2 E i y)) :
    rationalLE (scalarAbs (determinant (inst2 S J y) (inst1 N y)))
      (add (multiply (product C J y) (scalarAbs (determinant (inst2 S zero y) (inst1 N y))))
        (multiply (product A J y) (sum E J y))) ∈ theory D x := by
  rw [← magnitude_at,← magnitude_at]
  refine bound_of_steps ?_
  intro i hi
  rw [magnitude_at,magnitude_at]
  exact (links i hi).step_bound

#print axioms link.step_bound
#print axioms chain

end LeanProofs.IPRA.Analysis.RationalDeterminantVariation
