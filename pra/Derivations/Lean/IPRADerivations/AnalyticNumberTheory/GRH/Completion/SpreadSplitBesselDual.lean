import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselProjected

/-! The coefficient at a group element is the corresponding
entry in the first column of the regular projection. Its complex
conjugate is the first row entry. -/

set_option autoImplicit false
set_option maxHeartbeats 158000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel

open_ipra exports
open SpreadSingular (survivors subst_survivors)
open SpreadDualVolume (dimension matrices subst_dimension subst_matrices)
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalConjugation (point subst_point point_congr)
open GaussianRationalMatrixFiniteSums (scalarDot scalar_body_at subst_scalarData)
open GaussianRationalRightMapRank (rightMap subst_rightMap right_map_cell)
open GaussianRationalSyntheticDivision (qmul_congr)
open SpreadClassPairing (combination subst_combination entries combination_at)
open SpreadGramError (subst_inner)
open SpreadMatrixTrace (same subst_same read)
open SpreadOrthogonalProjector (adjoint subst_adjoint adjoint_at gram subst_gram)
open SpreadMatrixTrace (chain pre post assoc flip reverse_product star)
open SpreadProjectionPairing (orthogonal)
open GaussianRationalNaturalScale (naturalPoint subst_naturalPoint natural_point_mul)
open GaussianRationalConjugation (point_mul)
open SpreadGramError (real_natural)
open SpreadRamifiedBudget (accuracy)
open GaussianRationalConjugationFiniteOperations (point_sum point_body_at)
open GaussianRationalPermutationSum (contract subst_contract range_at)
open SpreadGramError (mixedTerm)
open SpreadOrthogonalProjector (product_canonical)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def firstColumn : PTm 2 := cell (var 1) (var 0) zero

def stars (D : PTm 2) : PTm 2 :=
  let M := fstT (var 1)
  adjoint (inst2 D (var 0) (sndT (var 1))) M M

theorem column_at (P g : PTm n) :
    Γ ⊢[PRAAx] inst2 firstColumn g P ≐ cell P g zero := by
  ipra_eval [inst2,firstColumn,subst_cell]

theorem stars_at (D : PTm 2) (g M y : PTm n) :
    Γ ⊢[PRAAx] inst2 (stars D) g (pairT M y) ≐ adjoint (inst2 D g y) M M := by
  change Γ ⊢[PRAAx] Syn.subst ![g,pairT M y] (stars D) ≐ _
  simp only [stars,subst_inst2,subst_adjoint,subst_fstT,subst_sndT,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_congr (adjoint (var 0) (var 1) (var 1) : PTm 2)
    with [congrInst2 D (Prf.eqRefl g) (snd_pair M y),fst_pair M y]

theorem coeff_value {P G g : PTm n} (hp : Γ ⊢[PRAAx] orthogonal P G)
    (hG : Γ ⊢[PRAAx] le one G) (hg : Γ ⊢[PRAAx] lt g G) :
    Γ ⊢[PRAAx] point (inst2 firstRow g P) ≐ cell P g zero :=
  (point_congr (first_at _ _)).eqTrans
    ((adjoint_at _ _ _ _ _ hG hg).eqSymm.eqTrans (read hp.andE₁ hg hG))

theorem coeff_dual {P G g : PTm n} (hp : Γ ⊢[PRAAx] orthogonal P G)
    (hG : Γ ⊢[PRAAx] le one G) (hg : Γ ⊢[PRAAx] lt g G) :
    Γ ⊢[PRAAx] point (inst2 firstColumn g P) ≐ cell P zero g :=
  (point_congr (column_at _ _)).eqTrans
    ((adjoint_at _ _ _ _ _ hg hG).eqSymm.eqTrans (read hp.andE₁ hG hg))

theorem stars_cell (D : PTm 2) (g M y i j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i M) (hj : Γ ⊢[PRAAx] lt j M) :
    Γ ⊢[PRAAx] cell (inst2 (stars D) g (pairT M y)) i j ≐ point (cell (inst2 D g y) j i) := by
  ipra_rw [stars_at D g M y] using [subst_cell]
  exact adjoint_at _ _ _ _ _ hj hi

#print axioms coeff_value
#print axioms coeff_dual
#print axioms stars_cell

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel
