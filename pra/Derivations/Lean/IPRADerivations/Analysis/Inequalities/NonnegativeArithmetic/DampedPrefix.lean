import IPRADerivations.Analysis.Inequalities.NonnegativeArithmetic.BinaryDampingWeight
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.WeightedSums.RationalAbelComparison
import IPRADerivations.Core.Descent

/-! # Damping the reciprocal terms of a sorted list

The weight depends on the size of the row even when the term is omitted.
This keeps the weights decreasing across gaps in the selected terms. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.BinaryDamping

open_ipra
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open GaussianEuclideanDistanceName (fraction)
open RationalArgmin (rationalEq)
open RationalDivision (rationalEq_refl rationalEq_of_eq rationalEq_trans
  multiply_rationalEq_congr rationalEq_multiply_zero_right)
open RationalGaussianEmbedding (scalarZero)

def factorBody (m D : PTm 1) (u : PTm 2) : PTm 2 :=
  factor (inst1 m (var 1)) (inst1 D (var 1)) u

theorem factor_at (m D : PTm 1) (u : PTm 2) (i : PTm 1) :
    inst2 (factorBody m D u) i (var 0) = factor m D (inst2 u i (var 0)) := by
  simp only [inst2, factorBody, subst_factor, subst_inst1, Syn.subst_var, Matrix.cons_val_one,
    Matrix.cons_val_zero, inst1_var]

def sorted (M : PRAModel) (x : M.V) (u : PTm 2) (N : PTm 1) : Prop :=
  ∀ i, lt i N ∈ theory M x → le (inst2 u (pred i) (var 0)) (inst2 u i (var 0)) ∈ theory M x

def restricted (M : PRAModel) (x : M.V) (m D N : PTm 1) (u P A : PTm 2) : Prop :=
  ∀ i, lt i N ∈ theory M x →
    (rationalEq (inst2 P i (var 0)) scalarZero ∈ theory M x ∧
     rationalEq (inst2 A i (var 0)) scalarZero ∈ theory M x) ∨
    (le one (inst2 u i (var 0)) ∈ theory M x ∧
     rationalEq (inst2 P i (var 0)) (fraction one (inst2 u i (var 0))) ∈ theory M x ∧
     rationalEq (inst2 A i (var 0)) (damped m D (inst2 u i (var 0))) ∈ theory M x)

variable {M : PRAModel} {x : M.V} {m D N : PTm 1} {u P A : PTm 2}

theorem restricted.weighted (h : restricted M x m D N u P A) :
    RationalAbel.weighted M x (factorBody m D u) P A N (var 0) := by
  intro i hi
  rw [factor_at]
  rcases h i hi with ⟨hp, ha⟩ | ⟨hu, hp, ha⟩
  · ipra_derive [hp, ha]
    exact rationalEq_trans ha (rationalEq_multiply_zero_right hp).eqSymm
  · ipra_derive [hu, hp, ha]
    exact rationalEq_trans ha (rationalEq_of_eq
      ((multiply_rationalEq_congr (rationalEq_refl _) hp).eqTrans (factor_reciprocal m D hu))).eqSymm

theorem descending (m D : PTm 1) (h : sorted M x u N) :
    RationalAbel.descending M x (factorBody m D u) N (var 0) := by
  simp only [RationalAbel.descending, factor_at]
  refine ⟨?_, ?_, fun i hi => ?_⟩
  · ipra_derive []
    exact (factor_bounds m D _).andE₂
  · ipra_derive []
    exact (factor_bounds m D _).andE₁
  · exact ipra_fact [hu := h i hi] => factor_antitone m D hu

#print axioms factor_at
#print axioms restricted.weighted
#print axioms descending

end LeanProofs.IPRA.Analysis.BinaryDamping
