import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPrefixCount
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalTableSizes

/-! # Early ideal sizes from a lower bound on the number of rows

A table containing at least y rows at cutoff C y has its
y-th smallest entry at most C y. Transfer that count to the
larger table before reading off the entry. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)

def rowDensity (M : PRAModel) (x : M.V) (E e d D C : PTm 1) : Prop :=
  ∀ y, le one y ∈ theory M x →
    le y (rowTotal E e d D (C * y) (C * y)) ∈ theory M x

variable {M : PRAModel} {x : M.V} {E e d D C v y l : PTm 1}

theorem rowDensity.length (h : rowDensity M x E e d D C) (ord : orderData E e d D ∈ theory M x)
    (hy : le one y ∈ theory M x) (fit : le (C * y) v ∈ theory M x) :
    le y (rowTotal E e d D v v) ∈ theory M x := by
  ipra_derive [ord,fit,lo := h y hy]
  exact le_trans (le_congr (.eqRefl _) (prefix_count ord fit).eqSymm lo)
    (rowTotal_mono E e d D v fit)

theorem rowDensity.early (h : rowDensity M x E e d D C) (ord : orderData E e d D ∈ theory M x)
    (fit : le (C * y) v ∈ theory M x) (hl : lt l y ∈ theory M x) :
    le (inst2 (tableSizes E e d D v) l (var 0)) (C * succ l) ∈ theory M x := by
  have hs := ipra_fact [hl,fit] => le_trans (mul_le_mul_left C hl) fit
  have pos : le one (succ l) ∈ theory M x := by
    ipra_derive []
    exact Common.one_le_succ _
  rw [tableSizes_at]
  ipra_derive [ord,hs,inside := h.length ord pos hs,lo := h (succ l) pos]
  have hr : _ ⊢[PRAAx] lt l (rowTotal E e d D v v) := inside
  have cut := le_congr (.eqRefl _) (prefix_count ord hs).eqSymm lo
  exact le_congr (padded_active hr).eqSymm (.eqRefl _) ((index_prefix _ hr).iffMpr cut)

#print axioms rowDensity.length
#print axioms rowDensity.early

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
