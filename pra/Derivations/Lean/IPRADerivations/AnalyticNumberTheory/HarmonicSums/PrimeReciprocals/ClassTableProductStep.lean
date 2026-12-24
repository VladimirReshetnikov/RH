import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.ClassTableMultiples
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalTableModel
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalTableAction

/-! # A reciprocal sieve step from a class kernel

The arithmetic of the row map supplies cancellation, the two size
laws and preservation of earlier tests. Only the action on class
addresses and the numerical value of the degree are needed here. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.ClassTable

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.AnalyticNumberTheory.HarmonicUpper.Division (productStep)

variable {b : ClassTable} {M : PRAModel} {x : M.V} {N t r q z : PTm 1}
  {act : PTm 3} {p : PTm 2}

theorem Valid.productStep (h : b.Valid M x N) (ht : lt t N ∈ theory M x)
    (degree : (b.degree t ≐ q) ∈ theory M x)
    (move : b.Acts M x t r act p z) :
    productStep M x b.limit b.count r b.v t q z (tableSizes b.E b.e b.d b.D b.v) p
      (tableLabels b.E b.e b.d b.D b.v act) b.tableProducts := by
  constructor <;> simp only [tableProducts_at,tableSizes_at]
  · intro l s _ _ inside eq
    exact h.cancel ht inside eq
  · intro l _ inside
    exact h.occupied ht inside
  · intro l _ inside
    ipra_derive [size := h.size ht inside,degree]
    exact size.eqTrans (congrMul degree (.eqRefl _))
  · intro l _ out
    ipra_derive [lower := h.cut ht out,degree]
    exact le_congr (.eqRefl _) (congrMul degree (.eqRefl _)) lower
  · intro l i _ hi inside
    exact h.earlier ht hi inside
  · intro l j _ hj inside
    exact h.action ht move hj inside

#print axioms Valid.productStep

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.ClassTable
