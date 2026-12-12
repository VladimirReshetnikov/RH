import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselReadProjection

/-! The covariance input needs only the values of the raw
errors at the translated addresses. Both the range proof and
the coefficients come from the permutation action. -/

set_option autoImplicit false
set_option maxHeartbeats 210000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel

open_ipra exports
open SpreadSingular (survivors subst_survivors)
open SpreadDualVolume (dimension matrices subst_dimension subst_matrices)
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalPermutationSum (contract subst_contract range_at inverse_at)
open GaussianRationalFiberVandermonde (delta delta_canonical)
open GaussianRationalConjugation (point_congr)
open GaussianRationalLagrangeCardinals (delta_equal delta_unequal)
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open GaussianTranslatedNonconstant (recode_eq recode_congr)
open SpreadRestriction (select subst_select select_at inclusion subst_inclusion orthonormal)
open SpreadTranslatedUnitary (isometry subst_isometry)
open SpreadMatrixTrace (same subst_same read post pre chain flip)
open SpreadOrthogonalProjector (adjoint subst_adjoint adjoint_at)
open SpreadIsometryPairing (identity_of_same)
open SpreadClassPairing (combination combination_at subst_combination)
open SpreadProjectionPairing (orthogonal)
open GaussianRationalFiberVandermonde (subst_delta)
open GaussianScalarColumnSelection (cell_congr)
open SpreadRepeatedEnergy (flattened subst_flattened)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def orbitRow (f loc T : PTm 2) (F V G d u t i : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift G) ⟶
    let L := Syn.shift d
    let a := inst2 f (inst2 loc (Syn.shift i) (Syn.shift u)) (pairT (var 0) (Syn.shift u))
    flattened (Syn.shift F) (rightMap (Syn.shift V) (inst2 T (var 0) (Syn.shift t)) L L L) L a)

def orbitValues (f loc V T : PTm 2) (F J G d u t : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift J) ⟶
    let A := inst2 V (var 0) (Syn.shift u)
    isometry A (Syn.shift d) ⋏ orbitRow f loc T (Syn.shift F) A (Syn.shift G)
      (Syn.shift d) (Syn.shift u) (Syn.shift t) (var 0))

ipra_subst orbitRow [Syn.subst_shift,Syn.shift_subst]
ipra_subst orbitValues [Syn.subst_shift,Syn.shift_subst]

private theorem orbit_cell (f loc : PTm 2) (F M B d g i u : PTm n)
    (h : Γ ⊢[PRAAx] lt (inst2 f (inst2 loc i u) (pairT g u)) B)
    (v : Γ ⊢[PRAAx] flattened F M d (inst2 f (inst2 loc i u) (pairT g u))) :
    let a := inst2 (address f loc) g (pairT i u)
    Γ ⊢[PRAAx] lt a B ⋏ flattened F M d a := by
  dsimp only
  ipra_rw [address_at f loc g i u] using [subst_flattened]
  exact .andI h v

theorem orbit_products (f inv loc T : PTm 2) (F V G B d u z t i : PTm n)
    (hi : Γ ⊢[PRAAx] lt (inst2 loc i u) B)
    (h : Γ ⊢[PRAAx] rowAction f inv G B z u)
    (v : Γ ⊢[PRAAx] orbitRow f loc T F V G d u t i) :
    Γ ⊢[PRAAx] products (address f loc) T F V G B d (pairT i u) t := by
  unfold products
  ipra_enter [hg] with [hi,h] using [subst_flattened,subst_rightMap,subst_rowAction]
  have r := (row_action_at h hg).andE₁
  exact orbit_cell f loc _ _ _ _ _ _ _ (range_at _ _ _ _ r.andE₁ hi) (v.allOpen.wk.impE hg)

theorem orbit_law (f inv loc back V T : PTm 2) (G P B J F d z u t : PTm n)
    (inc : Γ ⊢[PRAAx] inclusion loc back J B u)
    (h : Γ ⊢[PRAAx] rowAction f inv G B z u)
    (v : Γ ⊢[PRAAx] orbitValues f loc V T F J G d u t) :
    Γ ⊢[PRAAx] product_law loc (address f loc) V T (errorProjection f G P B u)
      (weights firstRow G P) F B J G d u t := by
  unfold product_law
  ipra_enter [hi] with [h,inc] using [subst_inclusion,subst_rowAction,subst_product_row,
    subst_weights,subst_errorProjection]
  have a := v.allOpen.wk.impE hi
  have b := (SpreadRestriction.image _ _ _ _ _ _ inc hi).andE₁
  exact .andI a.andE₁ (.andI (projection_row f loc _ _ _ _ _ b)
    (orbit_products f inv loc T _ _ _ _ _ _ _ _ _ b h a.andE₂))

#print axioms orbit_law

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel
