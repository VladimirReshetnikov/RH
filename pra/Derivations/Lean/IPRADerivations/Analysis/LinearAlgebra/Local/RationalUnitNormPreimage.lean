import IPRADerivations.Analysis.LinearAlgebra.Local.RationalUnitNormSearch
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalUnitCosetTest
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCyclicProductLaw

/-! # A bounded norm preimage can be found by testing unit words -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1900000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory mem_and_iff)
open LeanProofs.IPRA.Algebra.FiniteAlgebra.TranslationTable (read)
open LeanProofs.IPRA.Foundations.BoundedSyntax (leastAt leastAt_le leastAt_hit)
open RationalCyclicProduct (orbitProduct orbitProduct_congr)
open RationalMatrixAlgebra (matEq matEq_symm matEq_trans)
open RationalColumnHeight (height)

variable {M : PRAModel} {x : M.V} {p : OrderProgram} {S n v w u i H : PTm 1}
variable {U : PTm 1 → Prop} {D B : PTm 2}

/-- Correctness only requires the existence of a lift in the given height box. -/
theorem UnitSubgroup.search (h : UnitSubgroup M x p U)
    (ord : orderData p.E p.e p.d p.D ∈ theory M x) (test : UnitMembership M x p U D)
    (a : UnitColumn M x p u) (hu : U u) (bound : le (height u p.d) (read B v) ∈ theory M x)
    (norm : matEq (orbitProduct p.E p.e S p.d u n) v p.d one ∈ theory M x) :
    let w := read (liftWord p S n D B) v
    UnitColumn M x p w ∧ U w ∧ matEq (orbitProduct p.E p.e S p.d w n) v p.d one ∈ theory M x := by
  obtain ⟨j,hj,eq⟩ := a.word ord bound
  have b := word_unit ord (read B v) j
  have ok := (test b).mpr (h.congr a b (ipra_fact [eq] => matEq_symm eq) hu)
  let N := RationalColumnSearch.count p.d (read B v)
  let F := liftFormula p S n D B
  have z := word_unit ord (read B v) (leastAt F N ![v,var 0])
  dsimp only
  rw [liftWord_at,liftIndex_at]
  refine ⟨z,?_⟩
  apply And.imp_left (test z).mp
  apply mem_and_iff.mp
  ipra_derive [hj,ok,eq,norm]
  have found := ok.andI (matEq_trans (orbitProduct_congr p.E p.e S n eq) norm)
  rw [← liftFormula_at] at found
  have inside := lt_of_le_of_lt (leastAt_le F N ![v,var 0] (j := j) found) hj
  have hit := leastAt_hit F N ![v,var 0] inside
  unfold F at hit
  rw [liftFormula_at] at hit
  exact hit

#print axioms UnitSubgroup.search

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
