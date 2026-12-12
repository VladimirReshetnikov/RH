import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborPullAdjoint

/-! Literal symmetry of real self-adjoint tables. A table is real
when conjugation fixes the value of every entry, that is, sends each
entry to its recoding. Integer entries are real without being
canonical codes. Real tables are closed under adjoints, products and
transport of forms. A self-adjoint real table satisfies
cell A j i = cell A i j on the square, with no recoding: its entries
are conjugates, hence already canonical. This is the transpose
symmetry read by the Gauss sum modules, obtained here for every
transport of a real self-adjoint form by a real matrix. -/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRealSymmetric

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalHorner (qmul qmul_canonical)
open GaussianRationalConjugation (point subst_point point_congr point_mul point_canonical point_add
  point_zero point_embed)
open GaussianRationalConjugationFiniteOperations (pointBody point_body_at point_sum)
open GaussianRationalSyntheticDivision (qmul_congr qadd_congr qzero_add)
open GaussianRationalSyntheticCoefficientValues (qmul_recode_left qmul_recode_right)
open GaussianTranslatedNonconstant (recode subst_recode recode_congr recode_eq recode_canonical)
open GaussianRationalFiniteSum (sum_canonical)
open GaussianRationalMatrixFiniteSums (scalarBody scalar_body_at subst_scalarData)
open GaussianRationalRightMapRank (rightMap right_map_cell subst_rightMap)
open RationalGaussianEmbedding (embed)
open SpreadOrthogonalProjector (adjoint subst_adjoint adjoint_at involution)
open SpreadMatrixTrace (same subst_same flip read)
open SpreadNeighborTraceForm (pull)
open SpreadNeighborPullAdjoint (self_adjoint_pull self_adjoint_of_pull)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### Scalars fixed by conjugation -/

theorem conj_recode (q : PTm n) : Γ ⊢[PRAAx] point (recode q) ≐ point q :=
  (point_add _ _).eqTrans ((qadd_congr point_zero (.eqRefl _)).eqTrans
    (qzero_add _ (point_canonical q)))

theorem fixed_of_embed {q r : PTm n} (h : Γ ⊢[PRAAx] recode q ≐ embed r) :
    Γ ⊢[PRAAx] point q ≐ recode q :=
  (conj_recode q).eqSymm.eqTrans ((point_congr h).eqTrans ((point_embed r).eqTrans h.eqSymm))

theorem fixed_mul {a b : PTm n} (ha : Γ ⊢[PRAAx] point a ≐ recode a)
    (hb : Γ ⊢[PRAAx] point b ≐ recode b) :
    Γ ⊢[PRAAx] point (qmul a b) ≐ recode (qmul a b) :=
  (point_mul a b).eqTrans ((qmul_congr ha hb).eqTrans ((qmul_recode_left a (recode b)).eqTrans
    ((qmul_recode_right a b).eqTrans (recode_eq _ (qmul_canonical a b)).eqSymm)))

theorem fixed_point {q : PTm n} (h : Γ ⊢[PRAAx] point q ≐ recode q) :
    Γ ⊢[PRAAx] point (point q) ≐ recode (point q) :=
  (involution q).eqTrans (h.eqSymm.eqTrans (recode_eq _ (point_canonical q)).eqSymm)

/-! ### Real tables -/

def realRow (A N i : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift N) ⟶
    point (cell (Syn.shift A) (Syn.shift i) (var 0)) ≐
      recode (cell (Syn.shift A) (Syn.shift i) (var 0)))

def real (A M N : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift M) ⟶ realRow (Syn.shift A) (Syn.shift N) (var 0))

ipra_subst realRow [Syn.subst_shift,Syn.shift_subst,subst_point,subst_recode,subst_cell]
ipra_subst real [Syn.subst_shift,Syn.shift_subst,subst_realRow]

variable {A B T X S M N K d i j : PTm n}

theorem real_at (h : Γ ⊢[PRAAx] real A M N)
    (hi : Γ ⊢[PRAAx] lt i M) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] point (cell A i j) ≐ recode (cell A i j) := by
  have r : Γ ⊢[PRAAx] realRow A N i := by ipra_elim h at i with [hi] using [real,subst_realRow]
  ipra_elim r at j with [hj] using [realRow,subst_point,subst_recode,subst_cell]

theorem real_of_same (e : Γ ⊢[PRAAx] same A B M N) (h : Γ ⊢[PRAAx] real B M N) :
    Γ ⊢[PRAAx] real A M N := by
  unfold real
  ipra_enter [hi] with [e,h] using [subst_same,subst_real]
  unfold realRow
  ipra_enter [hj] with [hi,e,h] using [subst_same,subst_real]
  exact (point_congr (read e hi hj)).eqTrans
    ((real_at h hi hj).eqTrans (recode_congr (read e hi hj)).eqSymm)

theorem real_adjoint (h : Γ ⊢[PRAAx] real A M N) : Γ ⊢[PRAAx] real (adjoint A M N) N M := by
  unfold real
  ipra_enter [hj] with [h] using [subst_real,subst_adjoint]
  unfold realRow
  ipra_enter [hi] with [hj,h] using [subst_real,subst_adjoint]
  exact (point_congr (adjoint_at _ _ _ _ _ hi hj)).eqTrans
    ((fixed_point (real_at h hi hj)).eqTrans (recode_congr (adjoint_at _ _ _ _ _ hi hj)).eqSymm)

theorem real_product (ha : Γ ⊢[PRAAx] real A M N) (hb : Γ ⊢[PRAAx] real B N K) :
    Γ ⊢[PRAAx] real (rightMap A B M N K) M K := by
  unfold real
  ipra_enter [hi] with [ha,hb] using [subst_real,subst_rightMap]
  unfold realRow
  ipra_enter [hj] with [hi,ha,hb] using [subst_real,subst_rightMap]
  refine (point_congr (right_map_cell _ _ _ _ _ _ _ hi hj)).eqTrans (Prf.eqTrans ?_
    (recode_congr (right_map_cell _ _ _ _ _ _ _ hi hj)).eqSymm)
  refine (point_sum scalarBody _ _).eqTrans (Prf.eqTrans ?_
    ((GaussianRationalPermutationSum.sum_recode scalarBody _ _).eqTrans
      (recode_eq _ (sum_canonical _ _ _)).eqSymm))
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hk] with [hi,hj,ha,hb] using [subst_real,subst_scalarData]
  simp only [point_body_at]
  exact (point_congr (scalar_body_at _ _ _ _ _)).eqTrans
    ((fixed_mul (real_at ha hi hk) (real_at hb hk hj)).eqTrans
      (recode_congr (scalar_body_at _ _ _ _ _)).eqSymm)

theorem real_pull (ht : Γ ⊢[PRAAx] real T N N) (hx : Γ ⊢[PRAAx] real X N N) :
    Γ ⊢[PRAAx] real (pull T X N) N N :=
  real_product (real_adjoint hx) (real_product ht hx)

/-! ### Literal symmetry -/

private theorem crossed (hs : Γ ⊢[PRAAx] same (adjoint A d d) A d d)
    (hr : Γ ⊢[PRAAx] real A d d) (hi : Γ ⊢[PRAAx] lt i d) (hj : Γ ⊢[PRAAx] lt j d) :
    Γ ⊢[PRAAx] cell A i j ≐ recode (cell A j i) :=
  (read hs hi hj).eqSymm.eqTrans ((adjoint_at A d d j i hj hi).eqTrans (real_at hr hj hi))

theorem symmetric_at (hs : Γ ⊢[PRAAx] same (adjoint A d d) A d d)
    (hr : Γ ⊢[PRAAx] real A d d) (hi : Γ ⊢[PRAAx] lt i d) (hj : Γ ⊢[PRAAx] lt j d) :
    Γ ⊢[PRAAx] cell A j i ≐ cell A i j :=
  (crossed hs hr hj hi).eqTrans ((recode_congr (crossed hs hr hi hj)).eqTrans
    ((recode_eq _ (recode_canonical _)).eqTrans (crossed hs hr hi hj).eqSymm))

theorem symmetric_pull (hs : Γ ⊢[PRAAx] same (adjoint T N N) T N N)
    (ht : Γ ⊢[PRAAx] real T N N) (hx : Γ ⊢[PRAAx] real X N N)
    (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] cell (pull T X N) j i ≐ cell (pull T X N) i j :=
  symmetric_at (self_adjoint_pull X hs) (real_pull ht hx) hi hj

theorem symmetric_of_pull (hs : Γ ⊢[PRAAx] same (adjoint T N N) T N N)
    (ht : Γ ⊢[PRAAx] real T N N) (hx : Γ ⊢[PRAAx] real X N N)
    (e : Γ ⊢[PRAAx] same (pull T X N) S N N)
    (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] cell S j i ≐ cell S i j :=
  symmetric_at (self_adjoint_of_pull hs e) (real_of_same (flip e) (real_pull ht hx)) hi hj

#print axioms real_product
#print axioms symmetric_at
#print axioms symmetric_of_pull

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRealSymmetric
