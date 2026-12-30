import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalProjectedTraceApproximation
import IPRADerivations.Foundations.GeneratedModels.TermInduction
import IPRADerivations.Foundations.GeneratedModels.Derivations

/-! # Comparing projected determinants one degree at a time

At an arithmetic model point the list of paired tests may depend on
the degree. For each list entry only the first projected moment needs
to agree. Both bounded ranges include all indices named by terms at
the point, including indices above every standard numeral. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 21000

namespace LeanProofs.IPRA.Analysis.RationalCyclicAction

open_ipra


open LeanProofs.IPRA.Foundations.GeneratedModels (theory of_derivation)
open LeanProofs.IPRA.Foundations.GeneratedModels.TermHull (bounded_iff)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open RationalArgmin (rationalEq subst_rationalEq)
open RationalDivision (rationalEq_of_eq)
open RationalMatrixAlgebra
open RationalMatrixAverages (characters)
open RationalMatrixTraceAndProjectors (matTrace subst_matTrace matTrace_congr_matEq)
open RationalProximity (separationScale)
open RationalScalarDeterminantGaussianEmbedding (determinant)

theorem projectedTrace_one {n : ℕ} {Γ : List (Fm PTm n)} (A P m : PTm n) :
    Γ ⊢[PRAAx] projectedTrace A P m one ≐ matTrace (matMul A P m m m) m := by
  unfold projectedTrace one
  ipra_rw [power_succ,power_zero] using [subst_matTrace,subst_matMul]
  exact matTrace_congr_matEq (matMul_congr_left _ _ _ _ (matMul_id_right _ _ _))

variable {M : PRAModel} {t : M.V} {A P m B Q b k : PTm 1}

theorem characters_of_first_moments {U V : PTm 2} {N x y : PTm 1}
    (h : ∀ j : PTm 1, lt j N ∈ theory M t →
      (projectedTrace (inst2 U j x) P m one ≐ projectedTrace (inst2 V j y) Q b one) ∈ theory M t) :
    characters U V N P Q m b x y ∈ theory M t := by
  unfold characters
  refine (bounded_iff M t _ ?_ N).mpr ?_
  · exact trivial
  intro j hj
  simp only [subst_rationalEq,subst_matTrace,subst_matMul,subst_inst2,
    Syn.subst_inst_shift,Syn.subst_var,Syn.inst_zero]
  ipra_derive [e := h j hj]
  exact rationalEq_of_eq (((projectedTrace_one _ _ _).eqSymm.eqTrans e).eqTrans
    (projectedTrace_one _ _ _))

def momentApproximation (Ω : Set (Fm PTm 1)) (A P m B Q b i : PTm 1) : Prop :=
  let D := separationScale (projectedTrace A P m i) (projectedTrace B Q b i)
  ∃ (U V c : PTm 2) (N x y z : PTm 1),
    (∀ j : PTm 1, lt j N ∈ Ω →
      (projectedTrace (inst2 U j x) P m one ≐ projectedTrace (inst2 V j y) Q b one) ∈ Ω) ∧
    traceApproximation c U N z x A P m i D ∈ Ω ∧ traceApproximation c V N z y B Q b i D ∈ Ω

theorem momentApproximation.eq {i : PTm 1}
    (h : momentApproximation (theory M t) A P m B Q b i) :
    (projectedTrace A P m i ≐ projectedTrace B Q b i) ∈ theory M t := by
  obtain ⟨U,V,c,N,x,y,z,rows,l,r⟩ := h
  ipra_derive [a := characters_of_first_moments rows,l,r]
  exact projectedTrace_of_approximations c z a l r

theorem determinants_of_approximations {W L D X R E s : PTm 1}
    (l : restricted A P W L D m k ∈ theory M t) (r : restricted B Q X R E b s ∈ theory M t)
    (h : ∀ i : PTm 1, le i k ∈ theory M t → momentApproximation (theory M t) A P m B Q b i) :
    (k ≐ s ⋏ rationalEq (determinant D k) (determinant E s)) ∈ theory M t := by
  have mass := (h zero (of_derivation .nil (zero_le _))).eq
  have tr : sameProjectedTraces A P m B Q b k ∈ theory M t := by
    unfold sameProjectedTraces
    refine (bounded_iff M t _ ?_ k).mpr ?_
    · exact trivial
    intro i hi
    simp only [subst_rationalEq,subst_projectedTrace,PTm.subst_succ,
      Syn.subst_inst_shift,Syn.subst_var,Syn.inst_zero]
    ipra_derive [e := (h (succ i) hi).eq]
    exact rationalEq_of_eq e
  ipra_derive [l,r,mass,tr]
  exact determinants_of_projected_traces l r mass tr

#print axioms projectedTrace_one
#print axioms characters_of_first_moments
#print axioms momentApproximation.eq
#print axioms determinants_of_approximations

end LeanProofs.IPRA.Analysis.RationalCyclicAction
