import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalCompletedBasisLogBound
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianRationalReciprocal

/-! # Rational bound for the Gram determinant of a completed basis

The completion retains the first u columns and selects m − u coordinate
vectors. Apply Hadamard's inequality with a separate ratio for each group. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 10000

namespace LeanProofs.IPRA.Analysis.RationalOrthogonalBasis

open_ipra


open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalMetric (bounded)
open GaussianRationalReciprocal (bound_congr)
open RationalArgmin (rationalLE)
open RationalDeterminantGramMatrix (gramMatrix gram_matrix_nonzero)
open RationalGaussianEmbedding (embed)
open RationalGramBound (ratio)
open RationalGramColumnBound (positiveDens)
open RationalMatrixTraceAndProjectors (metricGram)
open RationalPositiveDefiniteHadamard (symmetric_positive_gram_bounded)
open RationalPositiveDefiniteInverse (quadForm)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalSymmetricFactorization (symmetric positivePivots symmetric_positive_nonzero)
open private twoCohortNumBody_lt twoCohortNumBody_ge twoCohortDenBody_lt twoCohortDenBody_ge from
  IPRADerivations.Analysis.LinearAlgebra.Gram.RationalCompletedBasisLogBound

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem completeBasis_gram_bounded (G V m u a b d f : PTm n)
    (hSym : Γ ⊢[PRAAx] symmetric G m) (hPos : Γ ⊢[PRAAx] positivePivots G m)
    (hPosV : Γ ⊢[PRAAx] positivePivots (metricGram G V m u) u)
    (hCapV : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift u) ⟶
      rationalLE (quadForm (Syn.shift G) (colVec (Syn.shift V) (Syn.shift m) (var 0)) (Syn.shift m))
        (Syn.shift (ratio a b))))
    (hDiag : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift m) ⟶
      rationalLE (cell (Syn.shift G) (var 0) (var 0)) (Syn.shift (ratio d f))))
    (hb : Γ ⊢[PRAAx] le one b) (hf : Γ ⊢[PRAAx] le one f) :
    let Y := completeBasis G V m u
    let Q := determinant (gramMatrix G Y m) m
    Γ ⊢[PRAAx] nonzero (determinant Y m) ⋏ nonzero Q ⋏
      bounded (embed Q) (pw a u * pw d (monus m u)) (pw b u * pw f (monus m u)) := by
  intro Y Q
  let y := twoCohortParam u a b d f
  have nz := completeBasis_nonzero_det G V m u hSym hPos hPosV
  have caps := completeBasis_diag_caps_two_cohort G V m u a b d f hSym hPos hPosV hCapV hDiag
  have pos : Γ ⊢[PRAAx] positiveDens twoCohortDenBody m y := by
    ipra_enter [_hi] with [hb,hf] using [y,subst_twoCohortParam]
    refine .orE (lt_or_le (var 0) (Syn.shift u)) ?_ ?_
    · exact le_congr (.eqRefl one) (twoCohortDenBody_lt Prf.hyp0).eqSymm hb.wk
    · exact le_congr (.eqRefl one) (twoCohortDenBody_ge Prf.hyp0).eqSymm hf.wk
  have rank := completeBasis_rank_eq_m G V m u hSym hPos hPosV
  have split := eq_add_of_le (le_of_eq_add rank.andE₂.andE₁)
  have numEq := (congrAp2 (prodF twoCohortNumBody) split (.eqRefl y)).eqTrans
    (natProd_split_const twoCohortNumBody u (monus m u) a d y
      (by ipra_enter [hi] using [y,subst_twoCohortParam]; exact twoCohortNumBody_lt hi)
      (by ipra_enter [hi] using [y,subst_twoCohortParam]; exact twoCohortNumBody_ge hi))
  have denEq := (congrAp2 (prodF twoCohortDenBody) split (.eqRefl y)).eqTrans
    (natProd_split_const twoCohortDenBody u (monus m u) b f y
      (by ipra_enter [hi] using [y,subst_twoCohortParam]; exact twoCohortDenBody_lt hi)
      (by ipra_enter [hi] using [y,subst_twoCohortParam]; exact twoCohortDenBody_ge hi))
  have bound := symmetric_positive_gram_bounded twoCohortNumBody twoCohortDenBody G Y m y
    hSym hPos pos caps
  exact .andI nz (.andI (gram_matrix_nonzero (symmetric_positive_nonzero G m hSym hPos) nz)
    (bound_congr (.eqRefl (embed Q)) numEq denEq bound))

#print axioms completeBasis_gram_bounded

end LeanProofs.IPRA.Analysis.RationalOrthogonalBasis
