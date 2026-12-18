import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicRepresentation
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicConstantNorm
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalScalarComposition

/-! A multiplication map that fixes the first power-basis vector
is the identity. Read the constant coefficients from this vector
before applying the scalar matrix formula. -/

set_option autoImplicit false
set_option maxHeartbeats 550000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalInverseUnit

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open GaussianMonicCyclicBasis (basis)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianPolynomialMonicCompanion (values values_lookup row_shape_at)
open GaussianPolynomialMultiplicationMatrix (slot slot_range)
open GaussianRationalFiberVandermonde (delta_canonical)
open GaussianRationalHorner (qmul)
open GaussianRationalSyntheticCoefficientValues (singleton_evaluation)
open GaussianRationalSyntheticDivision (qone)
open GaussianReciprocalHorner (qmul_one_right)
open GaussianScalarDiagonalDeterminant (diagonal)
open GaussianScalarIdentityDeterminant (identityTable identity_lookup)
open GaussianTranslatedNonconstant (recode_congr recode_eq)
open RationalBivariateGaussianEmbedding (embedded_row_shape)
open RationalGaussianEmbedding (embed embed_congr embed_one scalarOne scalarZero embed_canonical)
open RationalMonicConstantNorm (constantValues constant_matrix_cell)
open RationalRowSpanGaussianEmbedding (matrix matrix_lookup)
open RationalMonicAction (action)
open RationalColumnComposition (first at_first)
open RationalCompanionMatrix (unit unit_column)
open RationalSquareComposition (same sameRow lift)
open RationalMonicReadback (first_cell)
open RationalMonicConstant (constant evaluation lookup basis_entry)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem unit_at (F m i : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] cell (lift (unit m) m) i zero ≐ cell (action F (constant scalarOne m) m) i zero := by
  have h : Γ ⊢[PRAAx] cell (action F (constant scalarOne m) m) i zero ≐
      cell (diagonal (embed scalarOne) m m) i zero :=
    constant_matrix_cell _ _ _ _ _ _ _ hm (embedded_row_shape _ _ _) (embedded_row_shape _ _ _)
      (evaluation scalarOne m) hi hm
  ipra_rw [embed_one] at h
  exact (RationalColumnComposition.get (unit_column m zero hm) hi).eqTrans h.eqSymm

theorem coefficient (F G m i : PTm n)
    (h : Γ ⊢[PRAAx] first (action F G m) (lift (unit m) m) m)
    (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] embed (cell G i zero) ≐ qmul (basis m zero i) (embed scalarOne) := by
  have hs := slot_range m i hi
  have hm := le_trans (Common.one_le_succ i) hi
  have e := (first_cell F G m i hi).eqSymm.eqTrans ((at_first h hs).eqTrans
    ((unit_at F m (slot m i) hm hs).eqTrans (first_cell F (constant scalarOne m) m i hi)))
  exact e.eqTrans ((embed_congr (lookup _ _ _ hi)).eqTrans (basis_entry _ _ _))

private theorem evaluated (F G m i : PTm n)
    (h : Γ ⊢[PRAAx] first (action F G m) (lift (unit m) m) m)
    (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] entry (values (matrix G m one) m (embed scalarZero)) i ≐
      qmul (basis m zero i) (embed scalarOne) := by
  have len := row_shape_at _ _ _ i (embedded_row_shape G m zero) hi
  exact (values_lookup _ _ _ _ hi).eqTrans ((singleton_evaluation _ _ len).eqSymm.eqTrans
    ((recode_congr (matrix_lookup G m one i zero hi (le_refl one))).eqTrans
      ((recode_eq _ (embed_canonical _)).eqTrans (coefficient F G m i h hi))))

theorem coefficients (F G m : PTm n)
    (h : Γ ⊢[PRAAx] first (action F G m) (lift (unit m) m) m) :
    Γ ⊢[PRAAx] constantValues (matrix G m one) m (embed scalarZero) (embed scalarOne) := by
  unfold constantValues
  ipra_enter [hi] with [h]
  exact evaluated _ _ _ _ h hi

private theorem identity_at (F G m i j : PTm n)
    (h : Γ ⊢[PRAAx] constantValues (matrix G m one) m (embed scalarZero) qone)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] cell (action F G m) i j ≐ cell (identityTable m) i j := by
  have e := constant_matrix_cell (matrix F m one) (matrix G m one) m (embed scalarZero) qone i j
    (le_trans (Common.one_le_succ i) hi) (embedded_row_shape F m zero) (embedded_row_shape G m zero) h hi hj
  exact e.eqTrans ((RationalScalarComposition.entry qone m i j hi hj).eqTrans
    ((qmul_one_right _ (delta_canonical i j)).eqTrans (identity_lookup _ _ _ hi hj).eqSymm))

theorem identity (F G m : PTm n)
    (h : Γ ⊢[PRAAx] first (action F G m) (lift (unit m) m) m) :
    Γ ⊢[PRAAx] same (action F G m) (identityTable m) m := by
  have vals := coefficients F G m h
  ipra_rw [embed_one] at vals using [RationalMonicConstantNorm.subst_constantValues]
  unfold same sameRow
  ipra_enter [hi,hj] with [vals] using [RationalMonicConstantNorm.subst_constantValues,
    GaussianScalarIdentityDeterminant.subst_identityTable]
  exact identity_at _ _ _ _ _ vals hi hj

#print axioms coefficient
#print axioms identity

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalInverseUnit

namespace LeanProofs.IPRA.Analysis.RationalMonicUnit

export LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalInverseUnit
  (coefficient coefficients identity)

end LeanProofs.IPRA.Analysis.RationalMonicUnit
