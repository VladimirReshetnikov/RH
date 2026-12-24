import IPRADerivations.Analysis.LinearAlgebra.Local.RationalMaskForward
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalMaskReverse
import IPRADerivations.Foundations.GeneratedModels.SupportBijection

/-! # Counting selected rows by retained class and word

Both maps are inverse on the supports of the tests. Off the
supports neither the addresses nor the word grids need agree. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.ClassMask

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Foundations.GeneratedModels (sum_eq_of_bijection of_derivation)

variable {M : PRAModel} {x : M.V} {u : ClassMask} {v t : PTm 1}

theorem total (ord : orderData u.E u.e u.d u.D ∈ theory M x) (ht : le t v ∈ theory M x) :
    (ap2 (sumF (u.test v t)) (rowTotal u.E u.e u.d u.D v v) (var 0) ≐
      ap2 (sumF (u.cells t)) (u.count * wordLimit u.e u.d u.D t) (var 0)) ∈ theory M x := by
  refine sum_eq_of_bijection (u.project v t) (u.restore v t)
    (fun r _ => of_derivation .nil (test_bit u v t r)) ?_ ?_ ?_
  · intro z _
    rw [cells_at]
    exact of_derivation .nil (classRow_cases _ _ _ _ _ _ _)
  · intro r hr hit
    exact ipra_fact [ord,hr,hit] => forward ord hr hit
  · intro z hz hit
    exact ipra_fact [ord,ht,hz,hit] => reverse ord ht hz hit

#print axioms total

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.ClassMask
