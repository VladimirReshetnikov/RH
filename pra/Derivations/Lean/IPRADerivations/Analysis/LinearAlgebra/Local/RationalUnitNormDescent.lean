import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCorrectedPairReader

/-! # Solve the orbit equation for fixed units with equal finite labels -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1650000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Algebra.FiniteAlgebra (TranslationTable)
open LeanProofs.IPRA.Algebra.FiniteAlgebra.TranslationTable
  (read Related)
open RationalIntegralBlocks (subst_integerRect)
open RationalMatrixAlgebra (subst_matEq)
open RationalOrthogonalBasis (subst_vecZero)
open RationalCyclicProduct (subst_orbitProduct)
open RationalStarAlgebraTraceForm (subst_algMul)

variable {M : PRAModel} {x : M.V} {p : OrderProgram} {S n B η θ v w u i j : PTm 1}
variable {R : TranslationTable} {F G H J π U V Z K : PTm 2}

/-- For projections of actual fixed units the larger subgroup H
identifies no more elements than translation by the norm image. -/
def NormDescent (M : PRAModel) (x : M.V) (p : OrderProgram) (S : PTm 1)
    (R : TranslationTable) (F H π : PTm 2) (B : PTm 1) : Prop :=
  ∀ {η θ}, FixedUnit M x p S η → FixedUnit M x p S θ →
    Related M x R H B (read π η) (read π θ) →
    Related M x R F R.size (read π η) (read π θ)

theorem UnitLink.replace (h : UnitLink M x p S n η θ v)
    (eq : (w ≐ v) ∈ theory M x) : UnitLink M x p S n η θ w := by
  constructor
  · ipra_derive [eq,iv := h.integral]
    ipra_rw [eq] using [subst_integerRect]
    exact iv
  · ipra_derive [eq,lv := h.live]
    ipra_rw [eq] using [neg,subst_vecZero]
    exact lv
  · ipra_derive [eq,link := h.link]
    ipra_rw [eq] using [subst_matEq,subst_algMul,subst_orbitProduct]
    exact link

theorem UnitProjection.correct_pair (d : UnitProjection M x p S n R F G π Z) (t : PeriodicAction M x p S n)
    (k : KernelNormLift M x p S n R π K)
    (h : NormDescent M x p S R F H π B)
    (a : FixedUnit M x p S η) (b : FixedUnit M x p S θ)
    (same : Related M x R H B (read π η) (read π θ)) :
    UnitLink M x p S n η θ (read (correctedPair p S n R F π Z K) (pairT η θ)) := by
  obtain ⟨i,hi,e⟩ := h a b same
  obtain ⟨hj,u⟩ := R.preimage_spec F hi e
  obtain ⟨z,j⟩ := d.lift hj
  have r := d.correct t k a b z (ipra_fact [j,u] =>
    (congrInst3 R.op (.eqRefl _) (congrInst2 F j (.eqRefl (var 0))) (.eqRefl (var 0))).eqTrans u)
  apply r.2.2.replace
  ipra_derive []
  exact correctedPair_at p S n R F π Z K η θ

#print axioms UnitLink.replace
#print axioms UnitProjection.correct_pair

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
