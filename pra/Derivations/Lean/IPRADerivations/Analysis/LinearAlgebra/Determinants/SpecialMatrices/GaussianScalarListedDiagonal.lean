import IPRADerivations.Analysis.LinearAlgebra.Determinants.SpecialMatrices.GaussianScalarTriangularDeterminant
import IPRADerivations.Analysis.RationalArithmetic.FiniteProducts.Estimates.GaussianRationalFiniteUpperProduct

/-! # The literal diagonal matrix of a finite list

The table embeds the original list entries on its diagonal. Its
left action and product bound use those exact finite rows.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianScalarListedDiagonal

open_ipra
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalFiberVandermonde (delta table table_lookup)
open GaussianRationalHorner (canonical qmul qzero qmul_canonical)
open GaussianRationalMatrixFiniteSums (matrixProduct product_lookup scalarDot)
open GaussianRationalMetric (bounded)
open GaussianRationalSyntheticDivision (qmul_congr qmul_zero_left)
open GaussianScalarTriangularDeterminant (triangular belowZeros belowRow diagonalProduct diagonalBody)
open GaussianTranslatedNonconstant (recode recode_congr recode_eq)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "entry" => Foundations.MasterCertificate.entry
local notation "subst_entry" => Foundations.MasterCertificate.subst_entry

def body : PTm 3 := qmul (delta (var 0) (var 1)) (entry (var 2) (var 0))
def diagonal (L m : PTm n) : PTm n := table body m m L

ipra_subst diagonal

theorem cell_at (L m r j : PTm n) (hr : Γ ⊢[PRAAx] lt r m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] cell (diagonal L m) r j ≐ qmul (delta r j) (entry L r) := by
  simpa [diagonal, body, inst3] using table_lookup (Γ := Γ) body m m L r j hr hj

theorem diagonal_at (L m r : PTm n) (hr : Γ ⊢[PRAAx] lt r m) :
    Γ ⊢[PRAAx] cell (diagonal L m) r r ≐ recode (entry L r) :=
  (cell_at L m r r hr hr).eqTrans
    ((qmul_congr (GaussianRationalLagrangeCardinals.delta_equal _ _ (.eqRefl _)) (.eqRefl _)).eqTrans
      (GaussianRationalFiniteProduct.raw_one_left _))

theorem below_at (L m r j : PTm n) (hr : Γ ⊢[PRAAx] lt r m) (hj : Γ ⊢[PRAAx] lt j m)
    (order : Γ ⊢[PRAAx] lt j r) : Γ ⊢[PRAAx] cell (diagonal L m) r j ≐ qzero := by
  have ne : Γ ⊢[PRAAx] neg (r ≐ j) :=
    .impI (.impE (Common.ne_of_lt order).wk Prf.hyp0.eqSymm)
  exact (cell_at L m r j hr hj).eqTrans
    ((qmul_congr (GaussianRationalLagrangeCardinals.delta_unequal _ _ ne) (.eqRefl _)).eqTrans (qmul_zero_left _))

theorem diagonal_triangular (L m : PTm n) : Γ ⊢[PRAAx] triangular (diagonal L m) m := by
  apply Prf.orI₁
  refine .allI (.impI (.allI (.impI (.impI ?_))))
  let μ := Syn.shift (Syn.shift m)
  let ls := Syn.shift (Syn.shift L)
  let r : PTm (n+2) := var 1
  let j : PTm (n+2) := var 0
  let Δ := lt j r :: lt j μ :: lt r μ :: (Γ.map Fm.shift).map Fm.shift
  have rr : Δ ⊢[PRAAx] lt r μ :=
    (show lt r μ :: (Γ.map Fm.shift).map Fm.shift ⊢[PRAAx] lt r μ from Prf.hyp0).wk.wk
  have eq := below_at (Γ := Δ) ls μ r j rr Prf.hyp1 Prf.hyp0
  simpa only [Δ, μ, ls, r, j, List.map_cons, Fm.shift, subst_lt, subst_diagonal, Syn.shift, Syn.subst_var,
    Fin.succ_zero_eq_one] using
    (recode_congr eq).eqTrans (recode_eq _ GaussianRationalSyntheticDivision.qzero_canonical)

private def actionData (a X j : PTm n) : PTm n := pairT a (pairT X j)
private def actionBody : PTm 2 :=
  qmul (fstT (var 1)) (cell (fstT (sndT (var 1))) (var 0) (sndT (sndT (var 1))))

ipra_subst actionData

private theorem action_at (a X j k : PTm n) : Γ ⊢[PRAAx]
    inst2 actionBody k (actionData a X j) ≐ qmul a (cell X k j) := by
  have tail : Γ ⊢[PRAAx] sndT (actionData a X j) ≐ pairT X j := snd_pair _ _
  have read : Γ ⊢[PRAAx] cell (fstT (sndT (actionData a X j))) k (sndT (sndT (actionData a X j))) ≐ cell X k j := by
    ipra_congr (cell (var 0) (var 1) (var 2) : PTm 3)
      with [(congrFst tail).eqTrans (fst_pair _ _), .eqRefl k, (congrSnd tail).eqTrans (snd_pair _ _)]
  simpa only [actionBody, inst2, GaussianRationalHorner.subst_qmul, GaussianPolynomialDeterminantTerms.subst_cell,
    subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one] using
    qmul_congr (show Γ ⊢[PRAAx] fstT (actionData a X j) ≐ a from fst_pair _ _) read

/-- Left multiplication by the literal diagonal scales exactly the
row of the original matrix at the same index. -/
theorem left_action (L m X r j : PTm n) (hr : Γ ⊢[PRAAx] lt r m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] cell (matrixProduct (diagonal L m) X m) r j ≐ qmul (entry L r) (cell X r j) := by
  let d := actionData (entry L r) X j
  let p := GaussianRationalMatrixFiniteSums.scalarData (diagonal L m) X r j
  have terms : Γ ⊢[PRAAx] GaussianRationalFiniteSum.termsEqual GaussianRationalMatrixFiniteSums.scalarBody
      (GaussianRationalMatrixFiniteSums.deltaBody actionBody) m p (pairT r d) := by
    refine .allI (.impI ?_)
    let sh (u : PTm n) := Syn.shift u
    let Δ := lt (var 0) (sh m) :: Γ.map Fm.shift
    have rs : Δ ⊢[PRAAx] lt (sh r) (sh m) := (Order.shift_lt hr).wk
    let a := entry (sh L) (sh r)
    have left := (GaussianRationalMatrixFiniteSums.scalar_body_at (Γ := Δ) (diagonal (sh L) (sh m))
      (sh X) (sh r) (sh j) (var 0)).eqTrans
      ((qmul_congr (cell_at (sh L) (sh m) (sh r) (var 0) rs Prf.hyp0) (.eqRefl _)).eqTrans
        (GaussianReciprocalHorner.qmul_associative _ _ _))
    have right := (qmul_congr (Γ := Δ) (.eqRefl (delta (sh r) (var 0))) (action_at a (sh X) (sh j) (var 0)).eqSymm).eqTrans
      (GaussianRationalMatrixFiniteSums.delta_body_at actionBody (sh r) (var 0) (actionData a (sh X) (sh j))).eqSymm
    simpa only [Δ, sh, a, p, d, Syn.shift, GaussianRationalMatrixFiniteSums.subst_scalarData,
      subst_diagonal, subst_pairT, subst_actionData, subst_entry] using left.eqTrans right
  have oneTerm := action_at (Γ := Γ) (entry L r) X j r
  have canonicalValue := GaussianRationalHorner.canonical_congr oneTerm (qmul_canonical _ _)
  exact (product_lookup _ _ _ _ _ hr hj).eqTrans
    ((GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ terms).eqTrans
      ((GaussianRationalMatrixFiniteSums.sum_delta_canonical actionBody m r d hr canonicalValue).eqTrans oneTerm))

def listBody : PTm 2 := entry (var 1) (var 0)

/-- The diagonal product is the product of the original listed values
when the original entries are canonical. -/
theorem diagonal_product (L m : PTm n) (hL : Γ ⊢[PRAAx] Foundations.SequenceComposition.length L ≐ m)
    (hC : Γ ⊢[PRAAx] GaussianRationalSyntheticDivision.canonicalCoefficients L) :
    Γ ⊢[PRAAx] diagonalProduct (diagonal L m) m ≐ GaussianRationalFiniteProduct.qprod listBody m L := by
  apply GaussianRationalFiniteProduct.product_congr_bounded
  refine .allI (.impI ?_)
  let i : PTm (n+1) := var 0
  let Δ := lt i (Syn.shift m) :: Γ.map Fm.shift
  have lens : Δ ⊢[PRAAx] Foundations.SequenceComposition.length (Syn.shift L) ≐ Syn.shift m := by
    simpa only [Δ, i, Fm.shift, Syn.shift, Foundations.SequenceComposition.subst_length, Fm.subst_eq] using hL.shift.wk
  have cs : Δ ⊢[PRAAx] GaussianRationalSyntheticDivision.canonicalCoefficients (Syn.shift L) := by
    simpa only [Δ, i, Fm.shift, Syn.shift, GaussianRationalSyntheticDivision.subst_canonicalCoefficients] using hC.shift.wk
  have inList : Δ ⊢[PRAAx] lt i (Foundations.SequenceComposition.length (Syn.shift L)) :=
    lt_congr (.eqRefl _) lens.eqSymm Prf.hyp0
  have eq := (diagonal_at (Γ := Δ) (Syn.shift L) (Syn.shift m) i Prf.hyp0).eqTrans
    (recode_eq _ (GaussianRationalSyntheticDivision.canonical_coefficient_at _ _ cs inList))
  simpa only [Δ, i, Syn.shift, subst_diagonal, diagonalBody, listBody, inst2, subst_entry,
    GaussianPolynomialDeterminantTerms.subst_cell, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one] using eq

/-- The original list cap multiplies at its literal rational scale. -/
theorem diagonal_product_cap (L m U V : PTm n)
    (hL : Γ ⊢[PRAAx] Foundations.SequenceComposition.length L ≐ m)
    (hC : Γ ⊢[PRAAx] GaussianRationalSyntheticDivision.canonicalCoefficients L)
    (hV : Γ ⊢[PRAAx] le one V)
    (h : Γ ⊢[PRAAx] GaussianRationalFiniteUpperProduct.factorsBounded listBody m L U V) :
    Γ ⊢[PRAAx] bounded (diagonalProduct (diagonal L m) m) (pw U m) (pw V m) :=
  GaussianRationalReciprocal.bound_congr (diagonal_product L m hL hC).eqSymm (.eqRefl _) (.eqRefl _)
    (GaussianRationalFiniteUpperProduct.uniform_product_bound listBody m L U V hV h)

end LeanProofs.IPRA.Analysis.GaussianScalarListedDiagonal
