import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianOrthonormal

/-! # Exact isometries in a filtered Gaussian family

A single orthonormality condition on the retained rows supplies
the unitarity estimate for every projection using the filter. -/

set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 27000

namespace LeanProofs.IPRA.Analysis

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open Simultaneous hiding total subst_total
open GaussianMatrixEnergy
open GaussianRationalSyntheticBounds (subst_natCode)
open RationalArgmin (subst_rationalLE)
open RationalArithmetic (subst_multiply)
open RationalSignedPairing (moved_at)

variable {n : ℕ} {Γ : List (Fm PTm n)} {U T K : PTm 2}
  {W m s u t b q p d f i x y A : PTm n}

namespace GaussianMatrixEnergy

def retainedIsometries (T K : PTm 2) (s q p d f t x y : PTm n) :=
  let N := Simultaneous.total (Syn.shift q) (Syn.shift p) (Syn.shift d) (Syn.shift f)
  let g (side : Bool) := factorRank side (Syn.shift q) (Syn.shift p) (Syn.shift d) (Syn.shift f) (var 0)
  Fm.all (lt (var 0) N ⟶ neg (inst2 K (g false) (Syn.shift x) ≐ zero) ⟶
    neg (inst2 K (g true) (Syn.shift y) ≐ zero) ⟶
    orthonormal (inst2 T (var 0) (Syn.shift t)) (Syn.shift s) (Syn.shift s))

ipra_subst retainedIsometries [Syn.shift_subst,Syn.subst_shift,Simultaneous.subst_total,subst_factorRank,
  subst_inst2,subst_orthonormal]

theorem retainedIsometries_at (h : Γ ⊢[PRAAx] retainedIsometries T K s q p d f t x y)
    (hi : Γ ⊢[PRAAx] lt i (Simultaneous.total q p d f))
    (hx : Γ ⊢[PRAAx] neg (inst2 K (leftRank q p d f i) x ≐ zero))
    (hy : Γ ⊢[PRAAx] neg (inst2 K (rightRank q p d f i) y ≐ zero)) :
    Γ ⊢[PRAAx] orthonormal (inst2 T i t) s s := by
  ipra_elim h at i with [hi,hx,hy] using [retainedIsometries,Simultaneous.subst_total,subst_inst2,
    subst_factorRank,factorRank,subst_orthonormal]

end GaussianMatrixEnergy

namespace RationalProjectedEnergy.ProjectionData


theorem unitary_of_retained (P : ProjectionData n)
    (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (ky : Γ ⊢[PRAAx] neg (inst2 K zero y ≐ zero))
    (h : Γ ⊢[PRAAx] retainedIsometries T K s q p d f t x y) :
    Γ ⊢[PRAAx] (P.filtered K q p d f x y).unitaryBounds T s t := by
  dsimp only [unitaryBounds,filtered]
  unfold levelBounds
  ipra_enter [hj] with [hq,hp,ky,h] using [Samples.subst_length,Samples.subst_data,
    subst_retainedIsometries,subst_rationalLE,subst_multiply,subst_natCode,subst_total,subst_inst2]
  ipra_scope j sh Δ shifting [d,f]
  have row := Samples.locate_spec hq hp (Samples.size_pos d' f' hp ky) hj
  ipra_rw [defects_at,moved_at] using [subst_rationalLE,subst_multiply,subst_total,subst_defect]
  exact defect_price _ _ (retainedIsometries_at h row.andE₁ row.andE₂.andE₂.andE₁ row.andE₂.andE₂.andE₂)

#print axioms GaussianMatrixEnergy.retainedIsometries_at
#print axioms unitary_of_retained

end RationalProjectedEnergy.ProjectionData

end LeanProofs.IPRA.Analysis
