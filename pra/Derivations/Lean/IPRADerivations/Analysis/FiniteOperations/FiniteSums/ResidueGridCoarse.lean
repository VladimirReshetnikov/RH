import IPRADerivations.Analysis.FiniteOperations.FiniteSums.ResidueGridTotal
import IPRADerivations.Foundations.GeneratedModels.SumEquality

/-! # From agreement on the zero residue grid to a dilation estimate

A fine test need only agree with the coarse test at the points
obtained by appending zero digits. Its line variation controls
the discrepancy on the rest of the fine box. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.ResidueGrid

open_ipra
open LeanProofs.IPRA.Foundations
open CloseExtrema (close)
open GeneratedModels (theory sum_eq_model)
open ModelCompleteness (PRAModel)

variable {M : PRAModel} {x : M.V} {F G : PTm 2} {L q d K : PTm 1}

def atZero (M : PRAModel) (x : M.V) (F G : PTm 2) (L q d : PTm 1) : Prop :=
  ∀ w, lt w (pw L d) ∈ theory M x →
    (inst2 F (WordZip.join L q d w zero) (var 0) ≐ inst2 G w (var 0)) ∈ theory M x

theorem atZero.count_eq (agree : atZero M x F G L q d) :
    (count F L q d zero (var 0) ≐ ap2 (sumF G) (pw L d) (var 0)) ∈ theory M x := by
  unfold count
  refine sum_eq_model _ _ _ _ _ fun w hw => ?_
  ipra_derive [eq := agree w hw]
  exact (reader_at _ _ _ _ _ _ _).eqTrans eq

theorem regular.scaled (reg : regular M x F (L*q) d K)
    (hL : le one L ∈ theory M x) (hq : le one q ∈ theory M x)
    (agree : atZero M x F G L q d) :
    close (pw q d * (d * (pw L (pred d) * K))) (ap2 (sumF F) (pw (L*q) d) (var 0))
      (pw q d * ap2 (sumF G) (pw L d) (var 0)) ∈ theory M x := by
  have fit : lt zero (pw q d) ∈ theory M x := ipra_fact [hq] => pw_one_le hq d
  ipra_derive [bound := reg.total hL hq fit,eq := agree.count_eq]
  have scaled := congrMul (.eqRefl (pw q d)) eq
  exact .andI (le_congr (.eqRefl _) (congrAdd scaled (.eqRefl _)) bound.andE₁)
    (le_congr scaled (.eqRefl _) bound.andE₂)

#print axioms atZero.count_eq
#print axioms regular.scaled

end LeanProofs.IPRA.Analysis.ResidueGrid
