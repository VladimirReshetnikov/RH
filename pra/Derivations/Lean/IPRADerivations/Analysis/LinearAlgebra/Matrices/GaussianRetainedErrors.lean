import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianCompressionDifference

/-! # Entrywise tolerances on the retained action matrices

Use a common bound on the source entries and a precision for the
intertwining equations depending on that bound. Neither estimate
needs a lower bound on the dimensions. -/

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

private theorem product_room (a b : PTm n) :
    Γ ⊢[PRAAx] le (a*b) (succ (a+b)*succ (a+b)) :=
  Common.mul_le_mul (le_trans (le_add_right _ _) (le_succ_self _))
    (le_trans (le_add_left _ _) (le_succ_self _))

def rowDenominator (L m s A : PTm n) := succ (L*s*(m*A)+m*A)
def defectDenominator (s : PTm n) := succ (two*(num 8*num 8)*s+s)

ipra_subst rowDenominator []
ipra_subst defectDenominator []

private theorem row_room (L m s A : PTm n) :
    let D := rowDenominator L m s A
    let R := m*(one*A)
    Γ ⊢[PRAAx] le (L*(s*(s*(R*R)))) ((D*one)*(D*one)*s) := by
  intro D R
  have h := Common.mul_le_mul (product_room (Γ := Γ) (L*s*(m*A)) (m*A)) (le_refl s)
  exact le_congr (by unfold R; ipra_ring) (by unfold D rowDenominator; ipra_ring) h

private theorem defect_room (L s : PTm n) :
    let D := succ (L*s+s)
    Γ ⊢[PRAAx] le (L*(s*(s*(one*one)))) (D*D*one) := by
  intro D
  exact le_congr (by ipra_ring) (by unfold D; ipra_ring) (product_room (L*s) s)

def intertwining (U T K : PTm 2) (W m s q p d f b u t x y A : PTm n) :=
  let N := Simultaneous.total (Syn.shift q) (Syn.shift p) (Syn.shift d) (Syn.shift f)
  let g (side : Bool) := factorRank side (Syn.shift q) (Syn.shift p) (Syn.shift d) (Syn.shift f) (var 0)
  let R := rowError (inst2 T (var 0) (Syn.shift t)) (Syn.shift W) (inst2 U (var 0) (Syn.shift u))
    (Syn.shift m) (Syn.shift s)
  Fm.all (lt (var 0) N ⟶ neg (inst2 K (g false) (Syn.shift x) ≐ zero) ⟶
    neg (inst2 K (g true) (Syn.shift y) ≐ zero) ⟶
    radius R (Syn.shift s) (Syn.shift m) one
      (rowDenominator (pw (Syn.shift b) (num 31)) (Syn.shift m) (Syn.shift s) (Syn.shift A)))

ipra_subst intertwining [Syn.shift_subst,Syn.subst_shift,Simultaneous.subst_total,subst_factorRank,
  subst_inst2,subst_radius,subst_rowError,subst_rowDenominator]

theorem retained_of_intertwining (src : Γ ⊢[PRAAx] radius W m s A one)
    (h : Γ ⊢[PRAAx] intertwining U T K W m s q p d f b u t x y A) :
    Γ ⊢[PRAAx] retainedGram U T K W m s q p d f b u t x y := by
  unfold retainedGram
  ipra_enter [hi,hx,hy] with [src] using [Simultaneous.subst_total,subst_factorRank,subst_inst2,
    subst_radius,subst_compressedDifference,subst_rationalLE,subst_natCode,subst_multiply,subst_total]
  have e := ((h.allOpen.wk.wk.wk.impE hi).impE hx).impE hy
  exact compressedDifference_bound (le_refl one) (Common.one_le_succ _) src e (row_room _ _ _ _)

def unitaryEntries (T K : PTm 2) (s q p d f t x y : PTm n) :=
  let N := Simultaneous.total (Syn.shift q) (Syn.shift p) (Syn.shift d) (Syn.shift f)
  let g (side : Bool) := factorRank side (Syn.shift q) (Syn.shift p) (Syn.shift d) (Syn.shift f) (var 0)
  Fm.all (lt (var 0) N ⟶ neg (inst2 K (g false) (Syn.shift x) ≐ zero) ⟶
    neg (inst2 K (g true) (Syn.shift y) ≐ zero) ⟶
    radius (defect (inst2 T (var 0) (Syn.shift t)) (Syn.shift s))
      (Syn.shift s) (Syn.shift s) one (defectDenominator (Syn.shift s)))

ipra_subst unitaryEntries [Syn.shift_subst,Syn.subst_shift,Simultaneous.subst_total,subst_factorRank,
  subst_inst2,subst_radius,subst_defect,subst_defectDenominator]

theorem unitaryEntries_at (h : Γ ⊢[PRAAx] unitaryEntries T K s q p d f t x y)
    (hi : Γ ⊢[PRAAx] lt i (Simultaneous.total q p d f))
    (hx : Γ ⊢[PRAAx] neg (inst2 K (leftRank q p d f i) x ≐ zero))
    (hy : Γ ⊢[PRAAx] neg (inst2 K (rightRank q p d f i) y ≐ zero)) :
    Γ ⊢[PRAAx] radius (defect (inst2 T i t) s) s s one (defectDenominator s) := by
  ipra_elim h at i with [hi,hx,hy] using [unitaryEntries,Simultaneous.subst_total,subst_inst2,
    subst_factorRank,factorRank,subst_radius,subst_defect,subst_defectDenominator]

end GaussianMatrixEnergy

namespace RationalProjectedEnergy.ProjectionData

theorem filtered_unitaryBounds (P : ProjectionData n)
    (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (ky : Γ ⊢[PRAAx] neg (inst2 K zero y ≐ zero))
    (h : Γ ⊢[PRAAx] unitaryEntries T K s q p d f t x y) :
    Γ ⊢[PRAAx] (P.filtered K q p d f x y).unitaryBounds T s t := by
  dsimp only [unitaryBounds,filtered]
  refine levelBounds_of_radius (A := one) (B := defectDenominator s) (Common.one_le_succ _)
    (defect_room _ _) ?_
  unfold levelRadius
  ipra_enter [hj] with [hq,hp,ky,h] using [Samples.subst_length,Samples.subst_data,subst_unitaryEntries,
    subst_radius,subst_inst2,subst_defectDenominator]
  ipra_scope j sh Δ shifting [d,f]
  have row := Samples.locate_spec hq hp (Samples.size_pos d' f' hp ky) hj
  ipra_rw [defects_at,moved_at] using [subst_radius,subst_defect]
  exact unitaryEntries_at h row.andE₁ row.andE₂.andE₂.andE₁ row.andE₂.andE₂.andE₂

#print axioms GaussianMatrixEnergy.retained_of_intertwining
#print axioms filtered_unitaryBounds

end RationalProjectedEnergy.ProjectionData

end LeanProofs.IPRA.Analysis
