import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPlaceDetection

/-! # Reusing a recovery matrix at a smaller scale -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)

variable {M : PRAModel} {x : M.V} {p : OrderProgram} {n q R R' : PTm 1}

theorem PlaceRows.weaken_recovery (g : PlaceRows) (h : g.recovers M x p n q R)
    (leR : le R' R ∈ theory M x) : g.recovers M x p n q R' := by
  obtain ⟨A,T,E,m,B,D,S,cover,eq,dec,err,pos,room⟩ := h
  refine ⟨A,T,E,m,B,D,S,cover,eq,dec,err,pos,?_⟩
  ipra_derive [leR,room]
  exact le_trans (add_le_add_right _ (mul_le_mul_left _ (mul_le_mul_right _ leR))) room

#print axioms PlaceRows.weaken_recovery

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
