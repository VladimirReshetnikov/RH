import IPRADerivations.Analysis.Inequalities.NonnegativeArithmetic.SurfaceDilationScaling

/-! # Changing the term for a scaled sublattice count

Equality at the model point preserves the same coset partition. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.LatticeCount

open_ipra
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)

theorem scaledSublattice.congr {M : PRAModel} {x : M.V} {S : PTm 1 → PTm 1}
    {d t B J V W : PTm 1} (part : scaledSublattice M x S d t B J V)
    (eq : (V ≐ W) ∈ theory M x) :
    scaledSublattice M x S d t B J W := by
  obtain ⟨c,hc,dilation,f,y,total,rows⟩ := part
  refine ⟨c,hc,dilation,f,y,total,?_⟩
  intro i hi
  ipra_derive [eq,h := rows i hi]
  exact .andI (le_congr (.eqRefl _) (congrAdd eq (.eqRefl J)) h.andE₁)
    (le_congr eq (.eqRefl _) h.andE₂)

#print axioms scaledSublattice.congr

end LeanProofs.IPRA.Analysis.LatticeCount
