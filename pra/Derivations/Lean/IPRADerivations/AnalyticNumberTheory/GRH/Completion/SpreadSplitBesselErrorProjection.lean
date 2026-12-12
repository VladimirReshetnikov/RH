import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselRowAction

/-! Apply the split ideal to the rows of the unprojected error
table. The product address is given by the very same right
action used to construct the projection. -/

set_option autoImplicit false
set_option maxHeartbeats 190000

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

def errorProjection (f : PTm 2) (G P B u : PTm n) :=
  combination firstRow (operators f) G B P (pairT B u)

def address (f loc : PTm 2) : PTm 2 :=
  let i := fstT (var 1)
  let u := sndT (var 1)
  inst2 f (inst2 loc i u) (pairT (var 0) u)

ipra_subst errorProjection

theorem error_projection (f inv : PTm 2) (p N s A m B u : PTm n)
    (hp : Γ ⊢[PRAAx] SpreadSingular.field p N)
    (h : Γ ⊢[PRAAx] rowAction f inv (survivors p N s) B (parameters p N s) u) :
    Γ ⊢[PRAAx] orthogonal (errorProjection f (survivors p N s) (RegularFrame.ideal p N s A m) B u) B :=
  ideal_action _ _ _ _ _ _ _ _ hp (row_unitary _ _ _ _ _ _ h)

theorem address_at (f loc : PTm 2) (g i u : PTm n) :
    Γ ⊢[PRAAx] inst2 (address f loc) g (pairT i u) ≐ inst2 f (inst2 loc i u) (pairT g u) := by
  change Γ ⊢[PRAAx] Syn.subst ![g,pairT i u] (address f loc) ≐ _
  simp only [address,subst_inst2,subst_fstT,subst_sndT,subst_pairT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  exact congrInst2 f (congrInst2 loc (fst_pair _ _) (snd_pair _ _))
    (congrPairT (.eqRefl _) (snd_pair _ _))

theorem read_operator (f loc : PTm 2) (G B u g i j : PTm n)
    (hg : Γ ⊢[PRAAx] lt g G) (hi : Γ ⊢[PRAAx] lt (inst2 loc i u) B) (hj : Γ ⊢[PRAAx] lt j B) :
    Γ ⊢[PRAAx] cell (inst2 (operators f) g (pairT B u)) (inst2 loc i u) j ≐
      cell (select (address f loc) G B (pairT i u)) g j := by
  ipra_rw [operator_at f g B u] using [subst_cell]
  refine (SpreadRestriction.entry _ _ _ _ _ _ hi hj).eqTrans (Prf.eqTrans ?_
    (SpreadRestriction.entry _ _ _ _ _ _ hg hj).eqSymm)
  ipra_rw [address_at f loc g i u] using [subst_delta]

#print axioms error_projection
#print axioms read_operator

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel
