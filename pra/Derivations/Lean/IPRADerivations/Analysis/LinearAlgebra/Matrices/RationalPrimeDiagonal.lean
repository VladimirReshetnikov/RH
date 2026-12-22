import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalScalarDiagonal
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTriangularDeterminant
import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.RatioProducts
import IPRADerivations.Core.EvalTactics
import IPRADerivations.Foundations.SignedSums

/-! Independent signed row exponents for a rational matrix.
For a prescribed profile D the diagonal entries are p^(−Dᵢ).
The determinant is the ratio with the summed exponents, even
if individual entries have denominators divisible by p. -/

set_option autoImplicit false
set_option maxHeartbeats 620000

namespace LeanProofs.IPRA.Analysis.RationalPrimeDiagonal

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalFiberVandermonde (table table_lookup)
open GaussianRationalFiniteProduct (qprod product_prefix_congr)
open GaussianScalarTriangularDeterminant (belowZeros belowRow upper_triangular_det diagonalBody)
open RationalArithmetic (select_zero select_one)
open RationalGaussianEmbedding (embed embed_congr embed_eq_iff embed_zero scalarOne)
open RationalPrimeValuation (ratio value nonzero value_ratio congr_value subst_ratio)
open RationalRowSpanGaussianEmbedding (matrix matrix_lookup)
open RationalScalarDeterminantGaussianEmbedding (determinant determinant_embedding product_embedding)
open RationalScalarDiagonal (entry subst_entry)
open RationalTriangularDeterminant (diagCellBody)
open private diag_terms_equal diag_cell_at from
  IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTriangularDeterminant

variable {n : ℕ} {Γ : List (Fm PTm n)}

def factor (D : ZB) (p i y : PTm n) := ratio p (inst2 D.neg i y) (inst2 D.pos i y)
def body (D : ZB) : PTm 3 :=
  entry (factor D (fstT (var 2)) (var 0) (sndT (var 2))) (var 0) (var 1)
def diagonal (D : ZB) (p m y : PTm n) := table (body D) m m (pairT p y)
def cumulative (D : ZB) (p i y : PTm n) :=
  ratio p (ap2 (sumF D.neg) i y) (ap2 (sumF D.pos) i y)

ipra_subst factor [subst_ratio,subst_inst2]
ipra_subst diagonal
ipra_subst cumulative [subst_ratio]

theorem raw (D : ZB) (p m y i j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] cell (diagonal D p m y) i j ≐ entry (factor D p i y) i j := by
  refine (table_lookup (body D) m m (pairT p y) i j hi hj).eqTrans ?_
  ipra_eval [body]

theorem lookup (D : ZB) (p m y i j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] cell (matrix (diagonal D p m y) m m) i j ≐ embed (entry (factor D p i y) i j) :=
  (matrix_lookup _ _ _ _ _ hi hj).eqTrans (embed_congr (raw _ _ _ _ _ _ hi hj))

theorem triangular (D : ZB) (p m y : PTm n) :
    Γ ⊢[PRAAx] belowZeros (matrix (diagonal D p m y) m m) m := by
  unfold belowZeros belowRow
  ipra_enter [hi,hj,hji] using [subst_diagonal]
  ipra_scope [i,j] sh Δ shifting [p,m,y]
  have ne : Δ ⊢[PRAAx] neg (i ≐ j) := .impI ((Common.ne_of_lt hji).wk.impE Prf.hyp0.eqSymm)
  have hz := (lookup D p' m' y' i j hi hj).eqTrans
    ((embed_congr (select_zero _ _ _ (eqb_of_ne ne))).eqTrans embed_zero)
  exact (GaussianTranslatedNonconstant.recode_congr hz).eqTrans
    GaussianRationalMonicReconstruction.recode_zero

theorem ratio_one (p : PTm n) : Γ ⊢[PRAAx] ratio p zero zero ≐ scalarOne := by
  unfold ratio scalarOne
  ipra_rw [pw_zero p]

theorem partial_product (D : ZB) (p m y t : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (ht : Γ ⊢[PRAAx] le t m) :
    Γ ⊢[PRAAx] qprod diagonalBody t (matrix (diagonal D p m y) m m) ≐
      embed (cumulative D p t y) := by
  have e := (product_prefix_congr _ _ m _ _ t (diag_terms_equal (diagonal D p m y) m) ht).eqTrans
    (product_embedding diagCellBody t _).eqSymm
  refine e.eqTrans (embed_congr (RationalRatioPowers.ratio_product_sum diagCellBody D.neg D.pos
    p t (diagonal D p m y) y y hp ?_))
  ipra_enter [hi] with [ht] using [subst_diagonal]
  ipra_scope i sh Δ shifting [p,m,y]
  have hm := le_trans hi ht
  rw [diag_cell_at]
  exact (raw D p' m' y' i i hm hm).eqTrans (select_one _ _ _ (eqb_of_eq (.eqRefl i)))

theorem valuation (D : ZB) (p m y : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    let a := determinant (diagonal D p m y) m
    Γ ⊢[PRAAx] nonzero a ⋏ ZT.eq (value p a) (-(D.sum m y)) := by
  intro a
  have e := (determinant_embedding _ _).eqTrans ((upper_triangular_det _ _ (triangular D p m y)).eqTrans
    (partial_product D p m y m hp (le_refl _)))
  have v := value_ratio p (ap2 (sumF D.neg) m y) (ap2 (sumF D.pos) m y) hp
  have h := congr_value p a (cumulative D p m y) hp v.andE₁ ((embed_eq_iff _ _).iffMp e)
  exact .andI h.andE₁ (ZT.derive ((ZT.toZ_eq h.andE₂).trans (ZT.toZ_eq v.andE₂)))

#print axioms partial_product
#print axioms valuation

end LeanProofs.IPRA.Analysis.RationalPrimeDiagonal
