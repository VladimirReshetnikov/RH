import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPlacePrefixStart
import IPRADerivations.Foundations.QuotientCoordinates

/-! # Updating the two bounds when the next cell enters -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2800000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory cutBox cellBox mem_and_iff)
open LeanProofs.IPRA.Foundations

variable {M : PRAModel} {x : M.V} {p : OrderProgram} {g : PlaceRows} {V : PTm 2}
variable {S n q c X A Q D R L i j k m a v w : PTm 1}

theorem OrbitEstimate.step (h : OrbitEstimate M x p S n q V g c X A Q D R L)
    (hi : lt i n ∈ theory M x) (hj : lt j q ∈ theory M x) (hk : lt k (n*q) ∈ theory M x)
    (ih : prefixBound c A Q X (i*q+j) (g.size p.d i j (peakCell p S n q V i j)) k
      (unitSize p.d p.D (orbitValue p S n q V (cutBox one q k)))
      (g.size p.d i j (orbitValue p S n q V (cutBox one q k))) ∈ theory M x) :
    prefixBound c A Q X (i*q+j) (g.size p.d i j (peakCell p S n q V i j)) (succ k)
      (unitSize p.d p.D (orbitValue p S n q V (cutBox one q (succ k))))
      (g.size p.d i j (orbitValue p S n q V (cutBox one q (succ k)))) ∈ theory M x := by
  obtain ⟨hu,hv⟩ := mem_and_iff.mp (ipra_fact [hk] => QuotientCoordinates.bounds n q k hk)
  let E := peakCell p S n q V (quo k q) (rem k q)
  have cell := h.action.orbitMonomial_unit (cellBox (quo k q) (rem k q)) n h.units
  have prev := h.action.orbitMonomial_unit (cutBox one q k) n h.units
  have key : ((k ≐ i*q+j ⋏ g.size p.d i j E ≐ g.size p.d i j (peakCell p S n q V i j)) ⋎
      le (X * g.size p.d i j E) (c*Q)) ∈ theory M x := by
    rcases (h.bounds _ _ hu hv).at_flat hi hj with ⟨index,value⟩ | off
    · ipra_derive [index,value]
      exact .orI₁ (.andI index value)
    · ipra_derive [off,cost := h.factor]
      exact .orI₂ (le_trans off cost)
  have prod := h.cmp.product cell prev hi hj
  simp only [PlaceRows.size_at] at prod
  apply (prefixBound_iff g i j (h.action.orbitMonomial_unit _ n h.units)
    (cell.mul prev h.action.source) (h.action.cut_one_succ V q k)).mpr
  ipra_derive [hc := h.positive,hq := h.cmp.scale,hx := h.scale,ha := h.cost,hk,
    prec := h.precision,limit := h.cell_size hu hv,cap := cell.size_mul prev h.action.source,
    ih,prod,key]
  refine .andI (PlacePrefixError.height_succ limit ih.andE₁ cap) ?_
  ipra_cases key as [hit,off] with [hc,hq,hx,ha,hk,prec,limit,ih,prod]
  · exact PlacePrefix.step hc hq hx ha hk prec limit ih.andE₁ prod ih.andE₂
      (.inl ⟨hit.andE₁,hit.andE₂⟩)
  · exact PlacePrefix.step hc hq hx ha hk prec limit ih.andE₁ prod ih.andE₂ (.inr off)

#print axioms OrbitEstimate.step

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
