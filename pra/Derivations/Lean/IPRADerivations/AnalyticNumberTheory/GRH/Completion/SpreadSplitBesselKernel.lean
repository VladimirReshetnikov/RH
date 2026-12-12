import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselRegular

/-! Entries for the two finite sums in the Gram calculation.
The inner index k is the group element left after translating
by the inverse of g. -/

set_option autoImplicit false
set_option maxHeartbeats 160000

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
open GaussianRationalFubini (row_entry rowFirst)
open GaussianRationalFiniteSum (sum)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def shiftData (P z i j y : PTm n) := pairT (pairT P z) (pairT i (pairT j y))

ipra_subst shiftData

def shifted (inv D : PTm 2) : PTm 3 :=
  let a := fstT (var 2)
  let b := sndT (var 2)
  qmul (cell (fstT a) (var 0) (inst2 inv (var 1) (sndT a)))
    (cell (inst2 D (var 1) (sndT (sndT b))) (fstT b) (fstT (sndT b)))

def correlation (inv D : PTm 2) : PTm 3 :=
  qmul (cell (fstT (fstT (var 2))) zero (var 0)) (shifted inv D)

theorem shifted_at (inv D : PTm 2) (g k P z i j y : PTm n) :
    Γ ⊢[PRAAx] inst3 (shifted inv D) g k (shiftData P z i j y) ≐
      qmul (cell P g (inst2 inv k z)) (cell (inst2 D k y) i j) := by
  simp only [inst3,shifted,shiftData,subst_qmul,subst_cell,subst_inst2,subst_fstT,subst_sndT,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  have a := fst_pair (Γ := Γ) (pairT P z) (pairT i (pairT j y))
  have b := snd_pair (Γ := Γ) (pairT P z) (pairT i (pairT j y))
  refine qmul_congr ?_ ?_
  · have e := congrInst2 inv (.eqRefl k) a.sndE
    ipra_congr (cell (var 0) (var 1) (var 2) : PTm 3) with [a.fstE,Prf.eqRefl (Γ := Γ) g,e]
  · have e := congrInst2 D (.eqRefl k) b.sndE.sndE
    ipra_congr (cell (var 0) (var 1) (var 2) : PTm 3) with [e,b.fstE,b.sndE.fstE]

theorem correlation_at (inv D : PTm 2) (g k P z i j y : PTm n) :
    let a := shiftData P z i j y
    Γ ⊢[PRAAx] inst3 (correlation inv D) g k a ≐
      qmul (cell P zero g) (inst3 (shifted inv D) g k a) := by
  intro a
  simp only [inst3,correlation,subst_qmul,subst_cell,subst_fstT,Syn.subst_var,
    PTm.subst_zero,Matrix.cons_val_zero,Matrix.cons_val_two]
  refine qmul_congr ?_ (.eqRefl _)
  have e := (fst_pair (Γ := Γ) (pairT P z) (pairT i (pairT j y))).fstE
  unfold a shiftData
  ipra_rw [e] using [subst_cell]

#print axioms shifted_at
#print axioms correlation_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel
