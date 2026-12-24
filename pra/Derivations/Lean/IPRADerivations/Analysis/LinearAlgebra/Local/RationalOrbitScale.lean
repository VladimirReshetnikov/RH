import IPRADerivations.Analysis.LinearAlgebra.Local.RationalOrbitMonomialProduct
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalOrbitScaleTerms
import IPRADerivations.Foundations.GeneratedModels.BoxScale

/-! # Multiplying each entry of an exponent table by the same scalar -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1650000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory scaleBox scaleBox_at)
open RationalMatrixAlgebra (matEq subst_matEq)

variable {M : PRAModel} {x : M.V} {p : OrderProgram} {S n q : PTm 1}

/-- Packing the multiplier in the parameter gives a single fixed body as
it varies. This permits bounded induction on equality of the products. -/
theorem orbitMonomial_scaleBox (E e S d q n : PTm 1) (V : PTm 2) (A : PTm 3) (c : PTm 1) :
    matEq (orbitMonomial (scaledSeed V) (scaledTable A) E e S d q n (pairT c (var 0)))
      (orbitMonomial V (scaleBox c A) E e S d q n (var 0)) d one ∈ theory M x := by
  apply orbitMonomial_congr₂
  · intro j _
    ipra_derive []
    exact scaledSeed_at _ _ _ _
  · intro i j _ _
    rw [scaleBox_at]
    ipra_derive []
    exact scaledTable_at _ _ _ _ _

theorem PeriodicAction.scale_succ (t : PeriodicAction M x p S n) (V : PTm 2) (A : PTm 3)
    (q c : PTm 1) :
    matEq (orbitMonomial V (scaleBox (succ c) A) p.E p.e S p.d q n (var 0))
      (RationalStarAlgebraTraceForm.algMul p.E p.d
        (orbitMonomial V (scaleBox c A) p.E p.e S p.d q n (var 0))
        (orbitMonomial V A p.E p.e S p.d q n (var 0))) p.d one ∈ theory M x := by
  apply t.orbitMonomial_mul
  intro i j _ _
  rw [scaleBox_at,scaleBox_at]
  ipra_derive []
  ipra_ring

#print axioms orbitMonomial_scaleBox
#print axioms PeriodicAction.scale_succ

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
