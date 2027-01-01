import IPRADerivations.Analysis.Polynomials.Evaluation.GaussianMultinomialKernel
import IPRADerivations.Analysis.LinearAlgebra.Gram.GaussianReproducingKernel
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianMultinomialWeights
import IPRADerivations.Analysis.Exponential.Estimates.Magnitude.GaussianExponentialRealPartMajorant

/-! # The finite reproducing kernel on a pair of monomial columns

Only the first radix block needs to agree with genuine monomials.
The multinomial weight kills all entries beyond it. In particular
a power column can continue with ordinary powers above the block. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 8000

namespace LeanProofs.IPRA.Analysis.GaussianMultinomial

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Combinatorics.Multinomial (kernel_tail)
open GaussianExponentialRealPartMajorant (embed_natural)
open GaussianMultinomialWeights (kernel subst_kernel kernel_left)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalConjugation (point_congr subst_point)
open GaussianRationalFiniteSum (sum)
open GaussianRationalHorner (qzero qmul subst_qmul)
open GaussianRationalMatrixFiniteSums (scalar_body_at scalarDot subst_scalarData)
open GaussianRationalNaturalScale (natural_point_zero subst_naturalPoint)
open GaussianRationalReciprocal (power)
open GaussianRationalRightMapRank (rightMap subst_rightMap right_map_cell)
open GaussianRationalSyntheticDivision (qmul_congr qmul_zero_left qmul_zero_right)
open GaussianReproducingKernel (cross)
open RetainedGaussianZeroTail (zeroTail sum_without_zero_tail)
open SpreadOrthogonalProjector (adjoint subst_adjoint adjoint_at)
open TerminalNullFrame.MonomialValue (monomial subst_monomial)

variable {n : ℕ} {Γ : List (Fm PTm n)}
  {T N t X Y x y m g i j e : PTm n}

/-- A column of a rectangular array, restricted to one radix block. -/
def readsMonomials (X i x b N : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift (pw b N)) ⟶
    cell (Syn.shift X) (var 0) (Syn.shift i) ≐
      monomial (Syn.shift x) (Syn.shift b) (Syn.shift N) (var 0))

ipra_subst readsMonomials [subst_cell,subst_monomial]

theorem reads_at {b : PTm n} (h : Γ ⊢[PRAAx] readsMonomials X i x b N)
    (he : Γ ⊢[PRAAx] lt e (pw b N)) :
    Γ ⊢[PRAAx] cell X e i ≐ monomial x b N e := by
  ipra_elim h at e with [he] using [readsMonomials,subst_cell,subst_monomial]

theorem tail_cell (Y : PTm n) (room : Γ ⊢[PRAAx] le t T)
    (he : Γ ⊢[PRAAx] lt e m) (hj : Γ ⊢[PRAAx] lt j g)
    (high : Γ ⊢[PRAAx] le (pw (succ T) N) e) :
    Γ ⊢[PRAAx] cell (rightMap (kernel T N t m) Y m m g) e j ≐ qzero := by
  refine (kernel_left _ _ _ _ he hj).eqTrans ?_
  ipra_rw [kernel_tail room high,natural_point_zero] using [subst_qmul,subst_naturalPoint]
  exact qmul_zero_left _

theorem pairing (room : Γ ⊢[PRAAx] le t T) (size : Γ ⊢[PRAAx] le (pw (succ T) N) m)
    (hi : Γ ⊢[PRAAx] lt i g) (hj : Γ ⊢[PRAAx] lt j g)
    (hx : Γ ⊢[PRAAx] readsMonomials X i x (succ T) N)
    (hy : Γ ⊢[PRAAx] readsMonomials Y j y (succ T) N) :
    Γ ⊢[PRAAx] cell (cross (kernel T N t m) X Y m g) i j ≐
      power (sum pairsBody N (pairT x y)) t := by
  refine (right_map_cell _ _ _ _ _ _ _ hi hj).eqTrans
    (Prf.eqTrans ?_ (multinomial_of_entries pairsBody (pairs x y N) N (pairT x y) room ?_))
  · unfold scalarDot
    refine (sum_without_zero_tail _ _ _ _ size ?_).eqTrans ?_
    · unfold zeroTail
      ipra_enter [he,high] with [room,hj] using
        [subst_scalarData,subst_adjoint,subst_rightMap,subst_kernel]
      exact ipra_chain [scalar_body_at _ _ _ _ _,
        qmul_congr (.eqRefl _) (tail_cell _ room he hj high),qmul_zero_right _]
    · ipra_qsum_congr [he] with [hi,hj,hx,hy,size] using
        [expansion,subst_params,subst_pairs,subst_readsMonomials,subst_scalarData,
          subst_adjoint,subst_rightMap,subst_kernel]
      have small := lt_of_lt_of_le he size
      exact ipra_chain [scalar_body_at _ _ _ _ _,
        qmul_congr (adjoint_at _ _ _ _ _ small hi) (kernel_left _ _ _ _ small hj),
        qmul_congr (point_congr (reads_at hx he))
          (qmul_congr (embed_natural _).eqSymm (reads_at hy he)),
        ← term_pairs _ _ _ _ _ _,← terms_at _ _ _ _ _]
  · ipra_enter [hk] using [subst_pairs,subst_pairT]
    refine (pairs_at _ _ hk).eqTrans (Prf.eqSymm ?_)
    ipra_eval [pairsBody,subst_qmul,subst_point,LeanProofs.IPRA.Foundations.MasterCertificate.subst_entry]

#print axioms subst_readsMonomials
#print axioms reads_at
#print axioms tail_cell
#print axioms pairing

end LeanProofs.IPRA.Analysis.GaussianMultinomial
