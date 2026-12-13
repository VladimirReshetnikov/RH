import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicConstantNorm
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianFieldTactics

/-! A common scalar on the input coefficients pulls through every column of the monic companion orbit. -/

set_option autoImplicit false
set_option maxHeartbeats 430000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CyclotomicTowerNormOrbit

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianMonicCompanionAction (column column_lookup multiplication_matrix_cell)
open GaussianMonicOrbitCoordinates (literal_stage_coordinates)
open GaussianMonicShiftedOrbit (weighted_cell orbitTable subst_column)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianPolynomialMonicCompanion (rowShape subst_rowShape values subst_values)
open GaussianPolynomialMultiplicationMatrix (slot slot_range)
open GaussianRationalFiniteSum (termsEqual multiplyBody multiply_body_at sum_multiply)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalMatrixFiniteSums (scalarDot scalarData scalarBody scalar_body_at subst_scalarData)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianScalarDeterminant (evaluatedTable)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def scaled (G A f t : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift f) ⟶ entry (Syn.shift G) (var 0) ≐
    qmul (Syn.shift t) (entry (Syn.shift A) (var 0)))

ipra_subst scaled [Syn.subst_shift,Syn.shift_subst]

theorem at_index (G A f t k : PTm n)
    (h : Γ ⊢[PRAAx] scaled G A f t) (hk : Γ ⊢[PRAAx] lt k f) :
    Γ ⊢[PRAAx] entry G k ≐ qmul t (entry A k) := by
  ipra_elim h at k with [hk] using [scaled,subst_entry,subst_qmul]

private theorem commute (w t a : PTm n) :
    Γ ⊢[PRAAx] qmul w (qmul t a) ≐ qmul t (qmul w a) := by
  ipra_gauss_eq

private theorem term (M G A f t r k : PTm n)
    (h : Γ ⊢[PRAAx] scaled G A f t) (hk : Γ ⊢[PRAAx] lt k f) :
    Γ ⊢[PRAAx] inst2 scalarBody k (scalarData M (column G f) r zero) ≐
      inst2 (multiplyBody scalarBody) k (pairT t (scalarData M (column A f) r zero)) := by
  have read := (column_lookup G f k hk).eqTrans ((at_index _ _ _ _ _ h hk).eqTrans
    (qmul_congr (.eqRefl t) (column_lookup A f k hk).eqSymm))
  exact (scalar_body_at M (column G f) r zero k).eqTrans
    ((qmul_congr (.eqRefl _) read).eqTrans ((commute _ _ _).eqTrans
      ((qmul_congr (.eqRefl _) (scalar_body_at M (column A f) r zero k).eqSymm).eqTrans
        (multiply_body_at scalarBody t k _).eqSymm)))

theorem dot (M G A f t r : PTm n) (h : Γ ⊢[PRAAx] scaled G A f t) :
    Γ ⊢[PRAAx] scalarDot M (column G f) f r zero ≐ qmul t (scalarDot M (column A f) f r zero) := by
  refine Prf.eqTrans ?_ (sum_multiply scalarBody t f (scalarData M (column A f) r zero))
  apply GaussianRationalFiniteSum.sum_congr_bounded
  unfold termsEqual
  ipra_enter [hk] with [h] using [subst_scaled,subst_inst2,subst_scalarData,subst_column,PTm.subst_zero]
  exact term _ _ _ _ _ _ _ h hk

def table (F G f x : PTm n) :=
  evaluatedTable (GaussianPolynomialMultiplicationMatrix.matrix F G f zero zero) f x

ipra_subst table [GaussianScalarDeterminant.subst_evaluatedTable,GaussianPolynomialMultiplicationMatrix.subst_matrix,PTm.subst_zero]

private theorem read (F G f x r j : PTm n)
    (hf : Γ ⊢[PRAAx] le one f) (hF : Γ ⊢[PRAAx] rowShape F f zero)
    (hG : Γ ⊢[PRAAx] rowShape G f zero)
    (hr : Γ ⊢[PRAAx] lt r f) (hj : Γ ⊢[PRAAx] lt j f) :
    Γ ⊢[PRAAx] cell (table F G f x) r j ≐
      scalarDot (orbitTable F f zero x f j) (column (values G f x) f) f (slot f r) zero := by
  have hs := slot_range f r hr
  exact (multiplication_matrix_cell F G f zero zero x r j hr hj).eqTrans
    ((literal_stage_coordinates F G f zero zero x j _ hf hF hG hs).eqTrans
      (weighted_cell _ _ _ _ _ _ _ _ hs))

theorem matrix_cell (F G A f x t r j : PTm n)
    (hf : Γ ⊢[PRAAx] le one f) (hF : Γ ⊢[PRAAx] rowShape F f zero)
    (hG : Γ ⊢[PRAAx] rowShape G f zero) (hA : Γ ⊢[PRAAx] rowShape A f zero)
    (h : Γ ⊢[PRAAx] scaled (values G f x) (values A f x) f t)
    (hr : Γ ⊢[PRAAx] lt r f) (hj : Γ ⊢[PRAAx] lt j f) :
    Γ ⊢[PRAAx] cell (table F G f x) r j ≐ qmul t (cell (table F A f x) r j) :=
  (read F G f x r j hf hF hG hr hj).eqTrans
    ((dot (orbitTable F f zero x f j) _ _ _ _ (slot f r) h).eqTrans
      (qmul_congr (.eqRefl _) (read F A f x r j hf hF hA hr hj).eqSymm))

#print axioms at_index
#print axioms dot
#print axioms matrix_cell

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CyclotomicTowerNormOrbit
