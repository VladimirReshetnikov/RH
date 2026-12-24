import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCyclicNormAbsolute
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCyclicProductScale
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalRelativeNorm

/-! # Relative norms of cyclic products by descent on fixed elements -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1800000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open RationalCyclicProduct
open RationalIntegralBlocks (integerRect)
open RationalMatrixAlgebra (matEq matMul_congr_right matEq_trans matEq_symm)
open RationalMatrixScaling (scaleMat)
open RationalSignedInteger (natCode)
open RationalStarAlgebraTraceForm (algMul)
open RationalLevelBasis (cancel_scale)

variable {M : PRAModel} {x : M.V} {p q : OrderProgram} {S P n X Y Z a : PTm 1}

theorem CyclicDescent.unit_value (h : CyclicDescent M x p q S P n) :
    matEq (cyclicValue p q S P n p.enlarged.e) q.enlarged.e q.d one ∈ theory M x := by
  have ie := ipra_fact [ord := h.source] => ord.andE₂.andE₂.andE₁
  ipra_derive [op := h.projection.source,oq := h.projection.target,u := h.projection.unit,
    ord := h.source,fix := h.unit,eq := (h.value ie).2]
  have e := orbitProduct_unit n ord.andE₁.andE₁.andE₁ fix
  apply cancel_scale (transport_positive (q := q) p oq)
  exact ipra_chain matEq_trans [matEq_symm eq,
    matMul_congr_right (transportNum p q P) q.d p.d one e,
    transport_unit (p := p) (q := q) op oq u]

theorem CyclicDescent.link (h : CyclicDescent M x p q S P n)
    (ix : integerRect X p.d one ∈ theory M x) (iy : integerRect Y p.d one ∈ theory M x)
    (iz : integerRect Z p.d one ∈ theory M x)
    (eq : matEq (algMul p.enlarged.E p.d X Y) (scaleMat (natCode a) Z p.d one) p.d one ∈ theory M x) :
    matEq (algMul q.enlarged.E q.d (cyclicValue p q S P n X) (cyclicValue p q S P n Y))
      (scaleMat (natCode (pw a n)) (cyclicValue p q S P n Z) q.d one) q.d one ∈ theory M x := by
  obtain ⟨iu,fu⟩ := h.product ix
  obtain ⟨iv,fv⟩ := h.product iy
  obtain ⟨iw,fw⟩ := h.product iz
  refine h.projection.value_product iu iv iw (h.projects iu fu) (h.projects iv fv)
    (h.projects iw fw) ?_
  ipra_derive [ord := h.source,act := h.action,eq]
  exact orbitProduct_link n ord.andE₁.andE₁ act eq

theorem CyclicDescent.relativeNorm (h : CyclicDescent M x p q S P n) :
    RelativeNorm M x p.enlarged q.enlarged (cyclicReader p q S P n) n := by
  refine ⟨h.source,?_,?_,?_,?_,?_⟩
  · exact ipra_fact [oq := h.projection.target] => OrderProgram.enlarged_data (p := q) oq
  · intro X ix
    rw [cyclicReader_at]
    exact (h.value ix).1
  · rw [cyclicReader_at]
    exact h.unit_value
  · intro X ix
    rw [cyclicReader_at]
    exact h.absolute ix
  · intro X Y Z m _ ix iy iz eq
    simp only [cyclicReader_at]
    exact h.link ix iy iz eq

#print axioms CyclicDescent.unit_value
#print axioms CyclicDescent.link
#print axioms CyclicDescent.relativeNorm

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
