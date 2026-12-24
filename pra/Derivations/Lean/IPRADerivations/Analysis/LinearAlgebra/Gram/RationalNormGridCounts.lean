import IPRADerivations.Analysis.FiniteOperations.FiniteSums.ResidueGridComparison
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalNormGrid
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalNormProgressions

/-! # A surface bound for residue counts in a norm cutoff

In a digit box of side Lq translated by an arbitrary integral
center, count the points with absolute norm at most t on each
residue grid modulo q. Any two counts differ by at most
2 d² L^(d−1) in positive dimension. The result includes d = 0. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalAffineDeterminant

open_ipra
open LeanProofs.IPRA.Foundations
open GeneratedModels (theory)
open ModelCompleteness (PRAModel pra_of_models)
open NaturalDistance (absd)
open RationalIntegralBlocks (integerBasis integerRect)

def gridCount (E C d t L q r : PTm 1) :=
  ResidueGrid.count (gridTest E C (L*q) d t) L q d r (var 0)

theorem grid_compare_at {M : PRAModel} {x : M.V} {E C d L q r s : PTm 1} (t : PTm 1)
    (basis : integerBasis E d ∈ theory M x) (hc : integerRect C d one ∈ theory M x)
    (hL : le one L ∈ theory M x) (hq : le one q ∈ theory M x)
    (hr : lt r (pw q d) ∈ theory M x) (hs : lt s (pw q d) ∈ theory M x) :
    le (absd (gridCount E C d t L q r) (gridCount E C d t L q s))
      (d*(pw L (pred d)*(d+d))) ∈ theory M x := by
  have ha := ipra_fact [hL,hq] => Common.one_le_mul _ _ hL hq
  exact (grid_regular t basis hc ha).compare hL hq hr hs

theorem grid_compare (E C d t L q r s : PTm 1) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Fm.all (integerBasis E d ⟶ integerRect C d one ⟶
      le one L ⟶ le one q ⟶ lt r (pw q d) ⟶ lt s (pw q d) ⟶
      le (absd (gridCount E C d t L q r) (gridCount E C d t L q s))
        (d*(pw L (pred d)*(d+d)))) := by
  refine pra_of_models (.all (.imp (retained_basis _ _) (.imp (retained_rect _ _ _)
    (.qf ⟨trivial,trivial,trivial,trivial,trivial⟩)))) fun M x => ?_
  have hx : Fin.cases x Fin.elim0 = ![x] := by funext i; fin_cases i; rfl
  rw [hx]
  exact grid_compare_at (M := M) (x := x) (E := E) (C := C) (d := d)
    (L := L) (q := q) (r := r) (s := s) t

#print axioms grid_compare_at
#print axioms grid_compare

end LeanProofs.IPRA.Analysis.RationalAffineDeterminant
