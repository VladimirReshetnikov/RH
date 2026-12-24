import IPRADerivations.Analysis.LinearAlgebra.Local.RationalTableFactors
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalTableLabels
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalUnitPrefix

/-! # The unit and the remaining entries of a class table

At positive cutoff the first occupied row has size one. Its action is
the action of the principal class. Every other occupied row has size
at least two. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.ClassTable

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory mem_and_iff mem_neg_iff)
open RationalMatrixAlgebra (identityMat)

variable {b : ClassTable} {M : PRAModel} {x : M.V} {N t i l s : PTm 1}

def principal (b : ClassTable) := classIndex b.E b.e b.d b.D (identityMat b.d)

theorem Valid.unit (h : b.Valid M x N) (hv : le one b.v ∈ theory M x) :
    lt zero b.count ∈ theory M x ∧
    (inst2 (tableSizes b.E b.e b.d b.D b.v) zero (var 0) ≐ one) ∈ theory M x ∧
    (indexClass b.E b.e b.d b.D b.v zero ≐ b.principal) ∈ theory M x := by
  rw [tableSizes_at,← mem_and_iff,← mem_and_iff]
  ipra_derive [ord := h.ord,hv]
  ipra_rcases unit_row ord hv as ⟨h0,size,addr⟩
  exact ipra_and [h0,(padded_active h0).eqTrans size,addr]

theorem Valid.unit_action {act : PTm 3} {j : PTm 1}
    (h : b.Valid M x N) (hv : le one b.v ∈ theory M x)
    (fix : (inst3 act b.principal j (var 0) ≐ j) ∈ theory M x) :
    (inst3 (tableLabels b.E b.e b.d b.D b.v act) zero j (var 0) ≐ j) ∈ theory M x := by
  rw [tableLabels_at]
  ipra_derive [addr := (h.unit hv).2.2,fix]
  exact (congrInst3 act addr (.eqRefl j) (.eqRefl _)).eqTrans fix

theorem Valid.nonunit (h : b.Valid M x N)
    (hl : lt l b.count ∈ theory M x) (ne : (l ≐ zero) ∉ theory M x) :
    le two (indexSize b.E b.e b.d b.D b.v l) ∈ theory M x := by
  ipra_derive [ord := h.ord,hl,nz := mem_neg_iff.mpr ne]
  exact nonunit_size ord hl nz

#print axioms Valid.unit
#print axioms Valid.unit_action
#print axioms Valid.nonunit

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.ClassTable
