import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselPermutation

/-! Turn a right action on row indices into a family of
permutation matrices. Reading the product at row i follows
the first permutation and then the second. -/

set_option autoImplicit false
set_option maxHeartbeats 225000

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

variable {n : ℕ} {Γ : List (Fm PTm n)}

def operators (f : PTm 2) : PTm 2 :=
  let B := fstT (var 1)
  select f B B (pairT (var 0) (sndT (var 1)))

def successive (f : PTm 2) (B u v w : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift B) ⟶ inst2 f (var 0) (Syn.shift w) ≐
    inst2 f (inst2 f (var 0) (Syn.shift u)) (Syn.shift v))

ipra_subst successive [Syn.subst_shift,Syn.shift_subst]

theorem operator_at (f : PTm 2) (g B u : PTm n) :
    Γ ⊢[PRAAx] inst2 (operators f) g (pairT B u) ≐ select f B B (pairT g u) := by
  change Γ ⊢[PRAAx] Syn.subst ![g,pairT B u] (operators f) ≐ _
  simp only [operators,subst_select,subst_fstT,subst_sndT,subst_pairT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_congr (select f (var 0) (var 0) (pairT (var 1) (var 2)) : PTm 3)
    with [fst_pair B u,Prf.eqRefl (Γ := Γ) g,snd_pair B u]

theorem successive_at {f : PTm 2} {B u v w i : PTm n}
    (h : Γ ⊢[PRAAx] successive f B u v w) (hi : Γ ⊢[PRAAx] lt i B) :
    Γ ⊢[PRAAx] inst2 f i w ≐ inst2 f (inst2 f i u) v := by
  ipra_elim h at i with [hi] using [successive]

theorem selector_product (f inv : PTm 2) (B u v w : PTm n)
    (h : Γ ⊢[PRAAx] contract f inv B u) (hs : Γ ⊢[PRAAx] successive f B u v w) :
    Γ ⊢[PRAAx] same (select f B B w)
      (rightMap (select f B B u) (select f B B v) B B B) B B := by
  unfold same SpreadMatrixTrace.row
  ipra_enter [hi,hj] with [h,hs] using [subst_select,subst_contract,subst_successive,subst_rightMap]
  have hk := range_at _ _ _ _ h.andE₁ hi
  have eq := successive_at hs hi
  have a := (select_at f _ _ _ _ _ _ _ hi hj hk).eqTrans
    ((recode_congr (SpreadRestriction.entry f _ _ (Syn.shift (Syn.shift v)) _ _ hk hj)).eqTrans
      (recode_eq _ (delta_canonical _ _)))
  refine (SpreadRestriction.entry f _ _ _ _ _ hi hj).eqTrans (Prf.eqTrans ?_ a.eqSymm)
  ipra_rw [eq] using [subst_delta]

#print axioms operator_at
#print axioms selector_product

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel
