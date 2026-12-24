import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIntegralAdjugate
import IPRADerivations.Analysis.RationalArithmetic.Embeddings.GaussianSignedScalar
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalSignedSquares

/-! # Signed rows of the integral adjugate

The scaled inverse has integral entries. Its row paired with a column of
the original matrix gives the absolute determinant on the diagonal and
zero elsewhere. A caller may supply any signed summands representing the
entrywise products, including summands that vanish outside a chosen set. -/

set_option autoImplicit false
set_option maxHeartbeats 640000

namespace LeanProofs.IPRA.Analysis.RationalIntegralAdjugate

open_ipra
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianSignedScalar (signed_balance)
open RationalAlgebra (multiply_congr)
open RationalArithmetic (multiply subst_multiply)
open RationalDeterminantPrimeIntegral (integerMatrix)
open RationalGaussianEmbedding (embed_congr embed_equal)
open RationalIntegerNormalization (integerCode subst_normalize)
open RationalIntegralBlocks (integer_at)
open RationalLocalInversion (scaleMat scaleMat_at wellFormedRect_scaleMat)
open RationalMatrixAlgebra
open RationalNormalForm (normalize_fixed_point)
open RationalPositiveDefiniteInverse (ratInv)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalSignedInteger (code_mul natCode natCode_congr natCode_multiply normalize_one)
open RationalSignedSquares (encode encode_at sum_integer)
open RationalSupMetric (numeratorOf subst_numeratorOf denominatorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A N i j s : PTm n}

def signedEntry (A N i s : PTm n) : ZT n := numeratorOf (cell (adj A N) i s)
ipra_subst signedEntry [subst_numeratorOf,subst_cell,subst_adj]

theorem signed_entry (ia : Γ ⊢[PRAAx] integerMatrix A N)
    (nz : Γ ⊢[PRAAx] nonzero (determinant A N))
    (hi : Γ ⊢[PRAAx] lt i N) (hs : Γ ⊢[PRAAx] lt s N) :
    Γ ⊢[PRAAx] cell (adj A N) i s ≐ integerCode (signedEntry A N i s) := by
  have den : Γ ⊢[PRAAx] denominatorOf (cell (adj A N) i s) ≐ one :=
    integer_at (integral ia nz) hi hs
  have wf := wellFormedRect_at
    (wellFormedRect_scaleMat (natCode (weight A N)) (ratInv A N) N N) hi hs
  refine (normalize_fixed_point (cell (adj A N) i s) wf).eqSymm.eqTrans ?_
  ipra_rw [den] using [subst_normalize]
  exact normalize_one _

theorem signed_entry_mul {X : PTm n} {z : ZT n} (ia : Γ ⊢[PRAAx] integerMatrix A N)
    (nz : Γ ⊢[PRAAx] nonzero (determinant A N))
    (hi : Γ ⊢[PRAAx] lt i N) (hs : Γ ⊢[PRAAx] lt s N)
    (h : Γ ⊢[PRAAx] X ≐ integerCode z) :
    Γ ⊢[PRAAx] multiply (cell (adj A N) i s) X ≐ integerCode (signedEntry A N i s * z) :=
  (multiply_congr (signed_entry ia nz hi hs) h).eqTrans (code_mul _ _)

/-- Decode any signed presentation of the summands in a matrix product. -/
theorem signed_product_at {B M K : PTm n} (f : ZB) (y : PTm n)
    (hi : Γ ⊢[PRAAx] lt i M) (hj : Γ ⊢[PRAAx] lt j N)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift K) ⟶
      multiply (cell (Syn.shift B) (Syn.shift i) (var 0))
        (cell (Syn.shift A) (var 0) (Syn.shift j)) ≐ integerCode (f.val (var 0) (Syn.shift y)))) :
    Γ ⊢[PRAAx] cell (matMul B A M K N) i j ≐ integerCode (f.sum K y) := by
  refine (matMul_cell_eq_sum (encode f) y hi hj ?_).eqTrans (sum_integer _ _ _)
  ipra_enter [hs] using [subst_inst2,subst_cell,subst_multiply]
  rw [encode_at]
  exact (h.allOpen.wk.impE hs).eqSymm

private theorem scaled_identity_at (w : PTm n) (hi : Γ ⊢[PRAAx] lt i N)
    (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] cell (scaleMat (natCode w) (identityMat N) N N) i j ≐
      integerCode (ZT.ofNat (w * eqb i j)) := by
  have bit : Γ ⊢[PRAAx] cell (identityMat N) i j ≐ natCode (eqb i j) := by
    ipra_cases (eq_or_ne i j) as [he,hne] with [hi,hj]
    · exact (identityMat_diag N i j hi hj he).eqTrans (natCode_congr (eqb_of_eq he)).eqSymm
    · exact (identityMat_off N i j hi hj hne).eqTrans (natCode_congr (eqb_of_ne hne)).eqSymm
  exact (scaleMat_at _ _ _ _ _ _ hi hj).eqTrans
    ((multiply_congr (.eqRefl _) bit).eqTrans ((natCode_multiply _ _).eqTrans (normalize_one _)))

theorem signed_row_of_products (f : ZB) (y : PTm n) (ia : Γ ⊢[PRAAx] integerMatrix A N)
    (nz : Γ ⊢[PRAAx] nonzero (determinant A N))
    (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      multiply (cell (Syn.shift (adj A N)) (Syn.shift i) (var 0))
        (cell (Syn.shift A) (var 0) (Syn.shift j)) ≐ integerCode (f.val (var 0) (Syn.shift y)))) :
    Γ ⊢[PRAAx] ZT.eq (f.sum N y) (ZT.ofNat (weight A N * eqb i j)) := by
  have prod := signed_product_at (B := adj A N) (A := A) (K := N) f y hi hj h
  have action := embed_equal _ _ (matEq_at (left ia nz) hi hj)
  have read := scaled_identity_at (weight A N) hi hj
  exact signed_balance (a := (f.sum N y).pos) (b := (f.sum N y).neg)
    (c := weight A N * eqb i j) (d := zero)
    ((embed_congr prod.eqSymm).eqTrans (action.eqTrans (embed_congr read)))

#print axioms signed_entry
#print axioms signed_entry_mul
#print axioms signed_product_at
#print axioms signed_row_of_products

end LeanProofs.IPRA.Analysis.RationalIntegralAdjugate
