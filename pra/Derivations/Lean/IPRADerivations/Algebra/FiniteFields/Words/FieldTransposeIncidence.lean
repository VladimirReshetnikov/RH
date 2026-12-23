import IPRADerivations.Algebra.FiniteFields.Words.FieldRectangleTranspose
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedKilledImageBasis

/-! # Incidence counts for the field transpose

Expanding the field transpose and transposing the expansion give
the same number of invariant images in the kernel. The former uses
dual blocks on its domain and the latter uses companion blocks. -/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Algebra.FiniteFields

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField (valid subst_valid pos base)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
open FrameImages (killChange killedCount killedCount_basis)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p f H : PTm n}

theorem fieldRectangle_transpose_count (r s A j : PTm n) (hf : Γ ⊢[PRAAx] valid p f H) :
    let B := companionMatrix p f H
    let Y := fieldRectangle p f H r s A
    let Z := fieldRectangle p f H s r (transpose (pw p f) r s A)
    Γ ⊢[PRAAx] killedCount p (f*s) (f*r) f j Z (dualBlocks p f H r) B ≐
      killedCount p (f*s) (f*r) f j (transpose p (f*r) (f*s) Y) (companionBlocks p f H r) B := by
  dsimp only
  refine killedCount_basis _ (base hf) (copies_lt _ _ _ (pos hf)) (fieldHankel_copies r hf)
    (fieldHankel_intertwines r hf) ?_
  unfold killChange
  ipra_enter [_hx] with [hf] using [subst_valid,subst_size,subst_mul,subst_transpose,
    subst_fieldRectangle,subst_copies,subst_fieldHankel,Fm.iff]
  exact fieldRectangle_transpose_kernel _ _ _ _ _ hf

#print axioms fieldRectangle_transpose_count

end LeanProofs.IPRA.Algebra.FiniteFields
