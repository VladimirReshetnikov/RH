import IPRADerivations.Analysis.Polynomials.Annihilators.RationalAnnihilatorPolynomial
import IPRADerivations.Analysis.RationalArithmetic.Spans.RankAndAnnihilators.RationalOriginalAnnihilator
import IPRADerivations.Analysis.Polynomials.Elimination.Superelliptic.Subspaces.RationalSuperellipticSubspace
import IPRADerivations.Analysis.Polynomials.Elimination.Superelliptic.Subspaces.GaussianSuperellipticSubspaceFromSpan

/-!
# The actual rational annihilator polynomial vanishes on the original span

Preserve the original finite row dot products under scalar embedding.
The original existential row coefficients therefore give a zero of the
actual compiled rational polynomial at each original monomial vector.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalAnnihilatorOnSpan

open_ipra
open RationalOriginalAnnihilator (rowDot dotBody dot_body_at nullRows)
open RationalRowSpanGaussianEmbedding (matrix matrix_lookup hasCoefficients span_embedding)
open RationalPolynomialGaussianEmbedding (coefficients coefficient_lookup)
open RationalGaussianEmbedding (embed scalarZero)
open GaussianRationalRowElimination (dotData subst_dotData)
open GaussianWeightedMonomialBasis (count)
open RationalWeightedMonomialEvaluation (vector vector_embedding)
open RationalAnnihilatorPolynomial (polynomial evaluation_embedding)
open RationalCurvePointsGaussianEmbedding (functionZeros)
open GaussianRationalFiberGrouping (abscissa ordinate)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)

variable {n : ℕ} {Γ : List (Fm PTm n)}

ipra_subst nullRows [Syn.subst_shift, Syn.shift_subst]

theorem row_dot_embedding (A R N a r : PTm n) (hr : Γ ⊢[PRAAx] lt r R) : Γ ⊢[PRAAx]
    embed (rowDot A N a r) ≐ GaussianRationalRowElimination.rowDot (matrix A R N) N (coefficients a N) r := by
  refine (RationalGaussianRealPart.embed_sum dotBody N (dotData A a r)).eqTrans
    (GaussianRationalFiniteSum.sum_congr_bounded _ _ N _ _ ?_)
  ipra_enter [hCol] with [hr] using [RationalGaussianRealPart.embedBody, inst2]
  exact ((RationalPolynomialGaussianEmbedding.embed_congr (dot_body_at _ _ _ (var 0))).eqTrans
    (RationalGaussianEmbedding.embed_multiply _ _)).eqTrans
    ((GaussianRationalPowerAlgebra.qmul_commutative _ _).eqTrans
      ((GaussianRationalRowElimination.dot_body_at _ _ _ (var 0)).eqTrans
        (GaussianRationalSyntheticDivision.qmul_congr (matrix_lookup _ _ _ _ _ hr hCol)
          (coefficient_lookup _ _ _ hCol))).eqSymm)

theorem null_at (A R N a r : PTm n) (h : Γ ⊢[PRAAx] nullRows A R N a) (hr : Γ ⊢[PRAAx] lt r R) :
    Γ ⊢[PRAAx] rowDot A N a r ≐ scalarZero := by
  ipra_elim h at r with [hr] using [nullRows]

theorem null_rows_embedding (A R N a : PTm n) (h : Γ ⊢[PRAAx] nullRows A R N a) : Γ ⊢[PRAAx]
    GaussianRationalRowElimination.nullRows (matrix A R N) R N (coefficients a N) := by
  ipra_enter [hr] with [h]
  exact (row_dot_embedding _ _ _ _ (var 0) hr).eqSymm.eqTrans
    ((RationalPolynomialGaussianEmbedding.embed_congr (null_at _ _ _ _ (var 0) h hr)).eqTrans
      RationalGaussianEmbedding.embed_zero)

theorem polynomial_zero (A R a m e L x y : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (hNull : Γ ⊢[PRAAx] nullRows A R (count m e L) a)
    (hSpan : Γ ⊢[PRAAx] hasCoefficients A R (count m e L) (vector m e L x y)) : Γ ⊢[PRAAx]
    RationalArgmin.rationalEq (RationalBivariateGaussianEmbedding.bivariate (polynomial a m e L) m x y) scalarZero := by
  let N := count m e L
  let a' := coefficients a N
  let v := coefficients (vector m e L x y) N
  have bound := GaussianSuperellipticSubspaceFromSpan.span_dot_zero (matrix A R N) R N v a'
    (span_embedding A R N (vector m e L x y) hSpan) (null_rows_embedding A R N a hNull)
  have dot := GaussianRationalRowSpan.vector_dot_congr (Γ := Γ) (.eqRefl N) (vector_embedding m e L x y).eqSymm (.eqRefl a')
  exact (RationalGaussianEmbedding.zero_iff _).iffMp
    ((evaluation_embedding a m e L x y).eqTrans
      ((GaussianAnnihilatorPolynomialEvaluation.evaluation_equals_dot a' m e L (embed x) (embed y) hm).eqTrans
        (dot.eqTrans bound)))

theorem polynomial_zeros (A R a m e L P : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (hNull : Γ ⊢[PRAAx] nullRows A R (count m e L) a)
    (hSpan : Γ ⊢[PRAAx] RationalSuperellipticSubspace.pointMembership m e L P A R) :
    Γ ⊢[PRAAx] functionZeros (polynomial a m e L) m P := by
  ipra_enter [hi] with [hm, hNull, hSpan]
  exact polynomial_zero _ _ _ _ _ _ _ _ hm hNull
    (RationalSuperellipticSubspace.membership_at _ _ _ _ _ _ (var 0) hSpan hi)

theorem computed_polynomial_zeros (A R m e L P : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (hDeficit : Γ ⊢[PRAAx] RationalOriginalAnnihilator.deficit A R (count m e L))
    (hSpan : Γ ⊢[PRAAx] RationalSuperellipticSubspace.pointMembership m e L P A R) : Γ ⊢[PRAAx]
    functionZeros (polynomial (RationalOriginalAnnihilator.vector A R (count m e L)) m e L) m P :=
  polynomial_zeros A R _ m e L P hm (.andE₂ (.andE₂ (.andE₂ (RationalOriginalAnnihilator.certificate_of_deficit _ _ _ hDeficit)))) hSpan

theorem actual_rational_annihilator_span_zero_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 8
    (le one (var 3) ⟶ nullRows (var 0) (var 1) (count (var 3) (var 4) (var 5)) (var 2) ⟶
      hasCoefficients (var 0) (var 1) (count (var 3) (var 4) (var 5)) (vector (var 3) (var 4) (var 5) (var 6) (var 7)) ⟶
      RationalArgmin.rationalEq (RationalBivariateGaussianEmbedding.bivariate (polynomial (var 2) (var 3) (var 4) (var 5))
        (var 3) (var 6) (var 7)) scalarZero) :=
  closeUniv 8 (.impI (.impI (.impI (polynomial_zero _ _ _ _ _ _ _ _ Prf.hyp1.wk Prf.hyp1 Prf.hyp0))))

theorem actual_computed_rational_annihilator_zeros_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 6
    (le one (var 2) ⟶ RationalOriginalAnnihilator.deficit (var 0) (var 1) (count (var 2) (var 3) (var 4)) ⟶
      RationalSuperellipticSubspace.pointMembership (var 2) (var 3) (var 4) (var 5) (var 0) (var 1) ⟶
      functionZeros (polynomial (RationalOriginalAnnihilator.vector (var 0) (var 1) (count (var 2) (var 3) (var 4)))
        (var 2) (var 3) (var 4)) (var 2) (var 5)) :=
  closeUniv 6 (.impI (.impI (.impI (computed_polynomial_zeros _ _ _ _ _ _ Prf.hyp1.wk Prf.hyp1 Prf.hyp0))))

end LeanProofs.IPRA.Analysis.RationalAnnihilatorOnSpan
