import IPRADerivations.Analysis.LinearAlgebra.Local.RationalOrbitSingle

/-! # Matching the weight of a table to the length of an orbit prefix -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1800000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory padBox firstWeight box_sum_pad)
open RationalCyclicProduct (orbitProduct)
open LeanProofs.IPRA.RectangularSums (boxSum subst_boxSum)
open RationalMatrixAlgebra (matEq subst_matEq)

variable {M : PRAModel} {x : M.V} {p : OrderProgram} {V : PTm 2} {S n q v : PTm 1}
variable {A B : PTm 3} {H : PTm 2}

/-- A row of weight one, repeated i times at the end, realizes an orbit
prefix of length i by a table of exactly that weight. -/
theorem PeriodicAction.padded_prefix (t : PeriodicAction M x p S n) (V : PTm 2) {i : PTm 1}
    (hi : le i n ∈ theory M x) (wt : (firstWeight A q (var 0) ≐ one) ∈ theory M x) :
    (boxSum (padBox A (monus n i)) n q (var 0) ≐ i) ∈ theory M x ∧
    matEq (orbitMonomial V (padBox A (monus n i)) p.E p.e S p.d q n (var 0))
      (orbitProduct p.E p.e S p.d (monomial V A p.E p.e p.d q zero (var 0)) i) p.d one ∈ theory M x := by
  have len := ipra_fact [hi] => ((eq_add_of_le hi).eqTrans (add_comm _ _)).eqSymm
  constructor
  · ipra_derive [len,wt,h := box_sum_pad (M := M) (x := x) A (monus n i) i q]
    ipra_rw [len] at h using [subst_boxSum]
    exact h.eqTrans ((congrMul (.eqRefl i) wt).eqTrans (Common.mul_one_right' i).eqSymm)
  · ipra_derive [len,h := t.orbitMonomial_pad V A (monus n i) i q]
    ipra_rw [len] at h using [subst_matEq,subst_orbitMonomial]
    exact h

#print axioms PeriodicAction.padded_prefix

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
