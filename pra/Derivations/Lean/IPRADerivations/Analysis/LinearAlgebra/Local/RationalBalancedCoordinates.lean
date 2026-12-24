import IPRADerivations.Analysis.LinearAlgebra.Local.RationalBalanceBit
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalColumnComparison
import IPRADerivations.Foundations.GeneratedModels.Membership
import IPRADerivations.Foundations.GeneratedModels.TermInduction

/-! # Balance as a family of coordinate tests

At positive dimension the d-th power of the column height meets a
common bound exactly when every absolute coordinate does after raising
it to the same power. The tests use numerators throughout. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations
open GeneratedModels (theory mem_iff_iff of_derivation)
open GeneratedModels.TermHull (bounded)
open ModelCompleteness (PRAModel)
open RangeMaximum (mx_pow_bound)
open LeanProofs.IPRA.IntOrder (zabs)
open RationalColumnBudget (weight)
open RationalColumnComparison (coord)
open RationalColumnHeight (cell_le weight_at)

variable {M : PRAModel} {x : M.V} {d : PTm 1}

theorem balanced_iff_coordinates (E C X : PTm 1) (hd : le one d ∈ theory M x) :
    balanced E d C X ∈ theory M x ↔ ∀ j, lt j d ∈ theory M x →
      le (pw (zabs (coord X j)) d) (pw C d * norm E d X) ∈ theory M x := by
  constructor
  · intro h j hj
    ipra_derive [h,hj]
    exact le_trans (pw_le_pw d (cell_le X hj)) h
  intro rows
  have points := bounded M x
    (le (pw (inst2 weight (var 0) (Syn.shift X)) (Syn.shift d))
      (Syn.shift (pw C d * norm E d X))) trivial d (by
    intro j hj
    simp only [subst_le,pw,subst_ap2,subst_inst2,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift]
    ipra_derive [h := rows j hj]
    exact le_congr (congrAp2 powF (.eqRefl d) (weight_at X j).eqSymm) (.eqRefl _) h)
  ipra_derive [hd,points]
  exact mx_pow_bound weight hd points

theorem balancedBit_iff_coordinates (E C X : PTm 1) (hd : le one d ∈ theory M x) :
    (balancedBit E d C X ≐ one) ∈ theory M x ↔ ∀ j, lt j d ∈ theory M x →
      le (pw (zabs (coord X j)) d) (pw C d * norm E d X) ∈ theory M x :=
  (mem_iff_iff.mp (of_derivation (M := M) (x := x) .nil (balancedBit_iff E d C X))).trans
    (balanced_iff_coordinates E C X hd)

#print axioms balanced_iff_coordinates
#print axioms balancedBit_iff_coordinates

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
