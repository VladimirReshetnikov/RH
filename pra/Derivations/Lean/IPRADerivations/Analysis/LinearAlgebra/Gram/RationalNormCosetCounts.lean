import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalNormGrid
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalNormProgressions
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCosetBalance

/-! # Counting a norm cutoff in one lattice coset

In the box of side Lc translated by −cC, compare the full count
to c times the count in the coset of Y modulo A. For c = |det A|
the error is at most 2 d² c^d L^(d−1), uniformly in the cutoff. -/

set_option autoImplicit false
set_option maxRecDepth 9600

namespace LeanProofs.IPRA.Analysis.RationalAffineDeterminant

open_ipra
open RationalDeterminantPrimeIntegral (integerMatrix)
open RationalIntegralAdjugate (weight)
open RationalIntegralBlocks (integerRect)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open LeanProofs.IPRA.Foundations
open GeneratedModels (theory)
open ModelCompleteness (PRAModel pra_of_models)
open RationalImageTransport (integer_scale)
open RationalIntegralBlocks (integerBasis)
open RationalMatrixScaling (scaleMat)
open RationalSignedInteger (natCode)
open RationalCosetCode (balanced balance)

def cosetBound (E A C Y d t L : PTm 1) :=
  let c := weight A d
  balanced (gridTest E (scaleMat (natCode c) C d one) (L*c) d t) A C Y d L (d+d)

theorem norm_coset_at {M : PRAModel} {x : M.V} {E A C Y d L : PTm 1} (t : PTm 1)
    (basis : integerBasis E d ∈ theory M x) (ia : integerMatrix A d ∈ theory M x)
    (hC : integerRect C d one ∈ theory M x) (iy : integerRect Y d one ∈ theory M x)
    (nz : nonzero (determinant A d) ∈ theory M x)
    (hd : le one d ∈ theory M x) (hL : le one L ∈ theory M x) :
    cosetBound E A C Y d t L ∈ theory M x := by
  have center := ipra_fact [hC] => integer_scale (weight A d) hC
  have side := ipra_fact [hL,nz] => Common.one_le_mul _ _ hL nz
  exact balance ia nz hd hC iy hL (grid_regular t basis center side)

theorem norm_coset (E A C Y d t L : PTm 1) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Fm.all (integerBasis E d ⟶ integerMatrix A d ⟶
      integerRect C d one ⟶ integerRect Y d one ⟶ nonzero (determinant A d) ⟶
      le one d ⟶ le one L ⟶ cosetBound E A C Y d t L) := by
  refine pra_of_models (.all (.imp (retained_basis _ _) (.imp (retained_rect _ _ _)
    (.imp (retained_rect _ _ _) (.imp (retained_rect _ _ _)
      (.qf ⟨trivial,trivial,trivial,trivial,trivial⟩)))))) fun M x => ?_
  have hx : Fin.cases x Fin.elim0 = ![x] := by funext i; fin_cases i; rfl
  rw [hx]
  exact norm_coset_at (M := M) (x := x) (E := E) (A := A) (C := C)
    (Y := Y) (d := d) (L := L) t

#print axioms norm_coset_at
#print axioms norm_coset

end LeanProofs.IPRA.Analysis.RationalAffineDeterminant
