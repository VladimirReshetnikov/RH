import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPeakMatrix
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalShortUnit

/-! # A unit with small height in the weighted coordinates -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2200000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory mem_and_iff)
open RationalEmbeddedLength (entries)
open RationalIntegralAdjugate (weight)
open RationalIntegralBlocks (integerRect)

variable {M : PRAModel} {x : M.V} {p : OrderProgram} {G X r C L : PTm 1}

def peakUnit {n : ℕ} (E e d D G X r : PTm n) := shortUnit E e d D (peakMatrix G X r)

ipra_subst peakUnit

theorem CoordinateAction.peak_unit (a : CoordinateAction M x p.E (peakMatrix G X r) p.d p.d C)
    (ord : orderData p.E p.e p.d p.D ∈ theory M x) (ig : integerRect G p.d p.d ∈ theory M x)
    (nz : le one (weight G p.d) ∈ theory M x) (cap : entries G p.d p.d L ∈ theory M x)
    (dim : p.d ≐ two*r ∈ theory M x) (hr : le one r ∈ theory M x) (hx : le one X ∈ theory M x) :
    let w := peakUnit p.E p.e p.d p.D G X r
    UnitColumn M x p w ∧ le (imageHeight (peakMatrix G X r) p.d p.d w)
      (unitCost p C * (p.d * L * pw X (pred r))) ∈ theory M x := by
  have im := ipra_fact [ig,dim,hr] => (peak_matrix (X := X) ig dim hr).andE₁
  have b := ipra_fact [ig,nz,cap,dim,hr,hx] => peak_budget ig nz cap dim hr hx
  obtain ⟨live,bound⟩ := mem_and_iff.mp b
  exact a.short_unit ord im live bound

#print axioms CoordinateAction.peak_unit

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
