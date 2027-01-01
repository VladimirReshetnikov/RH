import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianRationalMatrixFiniteSums
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.QSumTactics
import IPRADerivations.Foundations.GeneratedModels.EnterTactic

/-! # Finite Gaussian sums in a generated model

A bound or scaling identity can be checked at each named index.
The index bound and term parameters belong to the model. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianGeneratedSum

open_ipra
open LeanProofs.IPRA.Foundations.GeneratedModels (Generated theory)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open GaussianRationalFiniteSum (sum)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalMatrixFiniteSums (sum_scale_of)
open GaussianRationalMetric (bounded subst_bounded)

variable {M : PRAModel} {z : M.V} (gen : Generated M z)
  {f g : PTm 2} {m a b c H D : PTm 1}
include gen

theorem bound (hd : le one D ∈ theory M z)
    (h : ∀ i, lt i m ∈ theory M z → bounded (inst2 f i a) H D ∈ theory M z) :
    bounded (sum f m a) (m*H) D ∈ theory M z := by
  have allTerms : Fm.all (lt (var 0) (Syn.shift m) ⟶
      bounded (inst2 f (var 0) (Syn.shift a)) (Syn.shift H) (Syn.shift D)) ∈ theory M z := by
    ipra_model_enter gen [i,hi] using [subst_bounded,subst_inst2]
    exact h i hi
  ipra_derive [hd,allTerms]
  exact QSumTactics.qsum_bounded _ _ _ _ _ hd allTerms

theorem scale (h : ∀ i, lt i m ∈ theory M z →
    (inst2 f i a ≐ qmul c (inst2 g i b)) ∈ theory M z) :
    (sum f m a ≐ qmul c (sum g m b)) ∈ theory M z := by
  have allTerms : Fm.all (lt (var 0) (Syn.shift m) ⟶
      inst2 f (var 0) (Syn.shift a) ≐ qmul (Syn.shift c) (inst2 g (var 0) (Syn.shift b))) ∈ theory M z := by
    ipra_model_enter gen [i,hi] using [Fm.subst_eq,subst_inst2,subst_qmul]
    exact h i hi
  ipra_derive [allTerms]
  exact sum_scale_of allTerms

#print axioms bound
#print axioms scale

end LeanProofs.IPRA.Analysis.GaussianGeneratedSum
