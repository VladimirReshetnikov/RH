import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselIdealRows

/-! For a unitary representation on the coded group, the
multiplication law at the identity already gives canonical
entries. This removes the recoding in left cancellation. -/

set_option autoImplicit false
set_option maxHeartbeats 210000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel

open_ipra exports
open SpreadSingular (survivors subst_survivors)
open SpreadDualVolume (dimension matrices subst_dimension subst_matrices)
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalPermutationSum (contract subst_contract range_at inverse_at)
open GaussianScalarColumnSelection (cell_congr)
open SpreadSingular (field subst_field groupWord subst_groupWord groupRank subst_groupRank
  product subst_product identity subst_identity reciprocal subst_reciprocal transportIndex
  subst_transportIndex word_belongs unit_belongs inverse_belongs rank_word product_congr
  rank_congr nonempty left_identity right_identity left_inverse right_inverse)
open SpreadClassPairing (combination)
open SpreadMatrixTrace (same subst_same read)
open SpreadProjectionPairing (orthogonal)
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open SpreadOrthogonalProjector (adjoint subst_adjoint)
open SpreadTranslatedUnitary (isometry subst_isometry)
open GaussianRationalHorner (canonical canonical_congr)
open GaussianRationalRightMapComposition (left_inverse_map_at)
open SpreadOrthogonalProjector (product_canonical)
open GaussianTranslatedNonconstant (recode_eq)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def unitaryRow (D : PTm 2) (G M z y g : PTm n) : Fm PTm n :=
  isometry (inst2 D g y) M ⋏ .all (lt (var 0) (Syn.shift G) ⟶
    let L := Syn.shift M
    let t := inst2 multiplyLeft (var 0) (pairT (Syn.shift g) (Syn.shift z))
    same (inst2 D t (Syn.shift y))
      (rightMap (inst2 D (Syn.shift g) (Syn.shift y)) (inst2 D (var 0) (Syn.shift y)) L L L) L L)

def unitary (D : PTm 2) (G M z y : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift G) ⟶
    unitaryRow D (Syn.shift G) (Syn.shift M) (Syn.shift z) (Syn.shift y) (var 0))

ipra_subst unitaryRow [Syn.subst_shift,Syn.shift_subst]
ipra_subst unitary [Syn.subst_shift,Syn.shift_subst]

theorem unitary_at {D : PTm 2} {G M z y g : PTm n}
    (h : Γ ⊢[PRAAx] unitary D G M z y) (hg : Γ ⊢[PRAAx] lt g G) :
    Γ ⊢[PRAAx] unitaryRow D G M z y g := by
  ipra_elim h at g with [hg] using [unitary,subst_unitaryRow]

theorem unitary_mul {D : PTm 2} {G M z y g k : PTm n}
    (h : Γ ⊢[PRAAx] unitary D G M z y) (hg : Γ ⊢[PRAAx] lt g G) (hk : Γ ⊢[PRAAx] lt k G) :
    Γ ⊢[PRAAx] same (inst2 D (inst2 multiplyLeft k (pairT g z)) y)
      (rightMap (inst2 D g y) (inst2 D k y) M M M) M M := by
  have e := (unitary_at h hg).andE₂
  ipra_elim e at k with [hk] using [subst_same,subst_rightMap]

theorem unitary_canonical (D : PTm 2) (p N s M y k i j : PTm n)
    (f : Γ ⊢[PRAAx] field p N)
    (h : Γ ⊢[PRAAx] unitary D (survivors p N s) M (parameters p N s) y)
    (hk : Γ ⊢[PRAAx] lt k (survivors p N s))
    (hi : Γ ⊢[PRAAx] lt i M) (hj : Γ ⊢[PRAAx] lt j M) :
    Γ ⊢[PRAAx] canonical (cell (inst2 D k y) i j) := by
  have hz := nonempty p N s f
  have e := (multiply_agrees p N s zero k f hz hk).eqTrans (RegularFrame.translate_zero _ _ _ _ f hk)
  have a := read (unitary_mul h hz hk) hi hj
  ipra_rw [e] at a using [subst_cell]
  exact canonical_congr a (product_canonical _ _ _ _ _ _ _ hi hj)

#print axioms unitary_canonical

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel
