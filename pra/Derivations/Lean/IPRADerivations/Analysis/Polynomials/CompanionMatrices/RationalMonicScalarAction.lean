import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicAction
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicConstantRows
import IPRADerivations.Analysis.Polynomials.Determinants.RationalEmbedding.RationalConstantMatrix
import IPRADerivations.Analysis.Polynomials.Horner.MonicDivision.RationalScalarRows

/-! # Action of the determinant of a constant matrix

In the quotient by a positive-degree monic polynomial, the computed
determinant acts by the same scalar on every power-basis vector.
The entry width is independent of the degree of the modulus. -/

set_option autoImplicit false
set_option maxHeartbeats 390000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.Analysis.RationalMonicAction

open_ipra
open GaussianPolynomialDeterminant (determinant_length)
open GaussianRationalMonicReduction (constant_evaluation)
open GaussianScalarDiagonalDeterminant (diagonal)
open GaussianTranslatedNonconstant (recode_eq)
open RationalBivariateGaussianEmbedding (embedded_row_shape)
open RationalConstantMatrix (padded determinant_evaluation)
open RationalGaussianEmbedding (embed embed_canonical scalarZero)
open RationalMonicConstant (constant)
open RationalMonicConstantRows (coincides subst_coincides constant_rows reduction)
open RationalMonicScalarRemainderSpecialization (scalarRows subst_scalarRows)
open RationalPolynomialDeterminantTermsGaussianEmbedding (embeddedTable)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalScalarRows (rows scalar reduced)
open RationalSquareComposition (same sameRow subst_same)
open private compare_source_cells from IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicConvolutionNorm

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem actions (F m X Y : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (e : Γ ⊢[PRAAx] scalarRows X m ≐ scalarRows Y m) :
    Γ ⊢[PRAAx] same (action F X m) (action F Y m) m := by
  have a : Γ ⊢[PRAAx] coincides (scalarRows X m) (scalarRows Y m) m := by
    ipra_rw [e] using [subst_coincides]
    unfold coincides
    ipra_enter [_hi]
    exact .eqRefl _
  unfold same sameRow
  ipra_enter [hi,hj] with [hm,a] using [subst_action,subst_coincides,subst_scalarRows]
  ipra_scope [i,j] sh Δ shifting [F,m,X,Y]
  exact compare_source_cells _ _ _ m' zero zero (embed scalarZero) i j hm
    (embedded_row_shape F' m' zero) (embedded_row_shape X' m' zero) (embedded_row_shape Y' m' zero)
    a hi hj

theorem constant_action (F D m q : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (e : Γ ⊢[PRAAx] D ≐ constant q m) :
    Γ ⊢[PRAAx] same (action F D m) (diagonal (embed q) m m) m := by
  have h := start F D m q hm
  unfold power at h
  ipra_rw [RationalMonicIteration.start F D m q] at h using [subst_same,subst_action]
  ipra_rw [e] using [subst_same,subst_action]
  exact h

theorem padded_action (F m A r d : PTm n) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] same (action (rows F m) (scalar F m (padded A r d) r d) m)
      (diagonal (embed (determinant A r)) m m) m := by
  let P := GaussianPolynomialDeterminant.determinant (embeddedTable (padded A r d) r d) r d
  have eq := reduction (Γ := Γ) (rows F m) P (determinant A r) m (r*d) hm (determinant_length _ _ _) (by
    ipra_enter using [P,GaussianPolynomialDeterminant.subst_determinant,
      RationalPolynomialDeterminantTermsGaussianEmbedding.subst_embeddedTable,
      RationalConstantMatrix.subst_padded,RationalScalarDeterminantGaussianEmbedding.subst_determinant]
    exact (determinant_evaluation _ _ _ _).eqTrans
      ((constant_evaluation _ _ _).eqTrans (recode_eq _ (embed_canonical _))).eqSymm)
  have e := (reduced F m (padded A r d) r d hm).eqTrans
    (eq.eqTrans (constant_rows (determinant A r) m hm).eqSymm)
  exact RationalSquareComposition.trans (actions _ _ _ _ hm e)
    (constant_action _ _ _ _ hm (.eqRefl _))

#print axioms actions
#print axioms constant_action
#print axioms padded_action

end LeanProofs.IPRA.Analysis.RationalMonicAction
