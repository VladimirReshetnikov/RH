import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalNormCoarse
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalNormProgressions

/-! # Dilation of a translated box with a norm cutoff

Enlarge the side and center by q and the cutoff by q^d. The
count changes by a factor of q^d up to an error bounded by
2 d² q^d L^(d−1) in positive dimension. -/

set_option autoImplicit false
set_option maxRecDepth 9600

namespace LeanProofs.IPRA.Analysis.RationalAffineDeterminant

open_ipra
open RationalIntegralBlocks (integerRect)
open LeanProofs.IPRA.Foundations
open GeneratedModels (theory)
open ModelCompleteness (PRAModel pra_of_models)
open RationalImageTransport (integer_scale)
open RationalIntegralBlocks (integerBasis)
open RationalMatrixScaling (scaleMat)
open RationalSignedInteger (natCode)
open CloseExtrema (close)

def boxCount (E C d t L : PTm 1) :=
  ap2 (sumF (gridTest E C L d t)) (pw L d) (var 0)

def dilationBound (E C d t L q : PTm 1) :=
  close (pw q d * (d * (pw L (pred d) * (d+d))))
    (boxCount E (scaleMat (natCode q) C d one) d (pw q d*t) (L*q))
    (pw q d * boxCount E C d t L)

theorem norm_dilation_at {M : PRAModel} {x : M.V} {E C d L q : PTm 1} (t : PTm 1)
    (basis : integerBasis E d ∈ theory M x) (hC : integerRect C d one ∈ theory M x)
    (hL : le one L ∈ theory M x) (hq : le one q ∈ theory M x) :
    dilationBound E C d t L q ∈ theory M x := by
  have center := ipra_fact [hC] => integer_scale q hC
  have side := ipra_fact [hL,hq] => Common.one_le_mul _ _ hL hq
  exact (grid_regular (pw q d*t) basis center side).scaled hL hq (norm_at_zero t basis hC hL hq)

theorem norm_dilation (E C d t L q : PTm 1) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Fm.all (integerBasis E d ⟶ integerRect C d one ⟶
      le one L ⟶ le one q ⟶ dilationBound E C d t L q) := by
  refine pra_of_models (.all (.imp (retained_basis _ _) (.imp (retained_rect _ _ _)
    (.qf ⟨trivial,trivial,trivial,trivial⟩)))) fun M x => ?_
  have hx : Fin.cases x Fin.elim0 = ![x] := by funext i; fin_cases i; rfl
  rw [hx]
  exact norm_dilation_at (M := M) (x := x) (E := E) (C := C) (d := d)
    (L := L) (q := q) t

#print axioms norm_dilation_at
#print axioms norm_dilation

end LeanProofs.IPRA.Analysis.RationalAffineDeterminant
