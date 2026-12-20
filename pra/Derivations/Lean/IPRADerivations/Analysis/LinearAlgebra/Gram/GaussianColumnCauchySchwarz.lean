import IPRADerivations.Core.Chain
import IPRADerivations.Analysis.LinearAlgebra.Gram.GaussianLatticeGeometry
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianPositiveCancellation
import IPRADerivations.Analysis.RationalArithmetic.Norms.GaussianBounds.GaussianRealEnergy

/-! # Cauchy–Schwarz for columns of Gaussian matrices -/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadCodedShellBounds

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianPositiveRealArithmetic (positive positive_congr positive_zero positive_sum positiveTerms)
open GaussianRationalConjugation (point point_congr subst_point)
open GaussianRationalConjugationFiniteOperations (point_sum point_body_at)
open GaussianRationalFiniteSum
  (sum sum_multiply multiplyBody multiply_body_at)
open GaussianRationalHorner (qzero qadd qmul canonical subst_qzero subst_qmul)
open GaussianRationalMatrixFiniteSums (scalarBody scalarData scalar_body_at subst_scalarData)
open GaussianRationalMetric (qsub qnegative qsub_canonical)
open GaussianRationalRightMapRank (rightMap right_map_cell subst_rightMap)
open GaussianRationalSyntheticDivision (qmul_congr qadd_congr qmul_zero_left)
open GaussianScalarColumnSelection (cell_congr)
open GaussianTranslatedNonconstant (recode)
open SpreadCodedLatticeGeometry (coded_isometry_zero_of_zero_diag)
open SpreadCodedMatrixAlgebra (canonical_at rightMap_canonical)
open SpreadOrthogonalProjector (adjoint adjoint_at subst_adjoint)
open GaussianRationalMatrixFiniteSums (zeroTerms sum_zero_of_terms)
open GaussianRationalConjugation (point_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)}

export GaussianRealEnergy (norm_positive)

export GaussianPositiveCancellation (point_eq_of_positive positive_cancel_natural positive_cancel_left)

private theorem dot_conj_term (u v : PTm n) :
    Γ ⊢[PRAAx] qmul (point v) u ≐ point (qmul (point u) v) := by
  ipra_gauss_eq

private theorem dot_conj_eq (F Y b N M i j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i N)
    (hj : Γ ⊢[PRAAx] lt j M) :
    Γ ⊢[PRAAx]
      cell (rightMap (adjoint Y b M) F M b N) j i ≐
        point (cell (rightMap (adjoint F b N) Y N b M) i j) := by
  refine ipra_chain [right_map_cell (adjoint Y b M) F M b N j i hj hi, ?_,
    (point_sum scalarBody b (scalarData (adjoint F b N) Y i j)).eqSymm,
    (point_congr (right_map_cell (adjoint F b N) Y N b M i j hi hj)).eqSymm]
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ b _ _ ?_
  ipra_enter [hr] with [hi, hj] using [subst_scalarData, subst_adjoint]
  rw [point_body_at]
  exact ipra_chain [scalar_body_at _ _ _ _ _, qmul_congr (adjoint_at _ _ _ _ _ hr hj) (.eqRefl _),
    dot_conj_term _ _, point_congr
      ((qmul_congr (adjoint_at _ _ _ _ _ hr hi).eqSymm (.eqRefl _)).eqTrans
        (scalar_body_at _ _ _ _ _).eqSymm)]

theorem gram_diag_positive (F b N i : PTm n)
    (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] positive (cell (rightMap (adjoint F b N) F N b N) i i) := by
  refine positive_congr (right_map_cell (adjoint F b N) F N b N i i hi hi).eqSymm
    (positive_sum scalarBody b _ ?_)
  unfold positiveTerms
  ipra_enter [hr] with [hi] using [subst_scalarData, subst_adjoint]
  exact positive_congr
    ((qmul_congr (adjoint_at _ _ _ _ _ hr hi).eqSymm (.eqRefl _)).eqTrans
      (scalar_body_at _ _ _ _ _).eqSymm)
    (norm_positive _)

private theorem cs_pointwise (t s u v : PTm n) :
    Γ ⊢[PRAAx]
      qmul (point (qsub (qmul t u) (qmul s v))) (qsub (qmul t u) (qmul s v)) ≐
        qadd
          (qadd (qmul (qmul (point t) t) (qmul (point u) u))
                (qmul (qmul (point s) s) (qmul (point v) v)))
          (qadd (qmul (qnegative (qmul (point t) s)) (qmul (point u) v))
                (qmul (qnegative (qmul (point s) t)) (qmul (point v) u))) := by
  ipra_gauss_eq

private theorem cs_collect (e f p : PTm n) (he : Γ ⊢[PRAAx] point e ≐ e) :
    Γ ⊢[PRAAx]
      qadd
        (qadd (qmul (qmul (point p) p) e) (qmul (qmul (point e) e) f))
        (qadd (qmul (qnegative (qmul (point p) e)) p) (qmul (qnegative (qmul (point e) p)) (point p))) ≐
        qmul e (qsub (qmul e f) (qmul (point p) p)) := by
  ipra_gauss_eq with [he]

private def csT (z : PTm n) : PTm n := fstT (fstT z)
private def csS (z : PTm n) : PTm n := sndT (fstT z)
private def csF (z : PTm n) : PTm n := fstT (fstT (sndT z))
private def csY (z : PTm n) : PTm n := sndT (fstT (sndT z))
private def csI (z : PTm n) : PTm n := fstT (sndT (sndT z))
private def csJ (z : PTm n) : PTm n := sndT (sndT (sndT z))
private def csU (r z : PTm n) : PTm n := cell (csF z) r (csI z)
private def csV (r z : PTm n) : PTm n := cell (csY z) r (csJ z)

ipra_subst csT
ipra_subst csS
ipra_subst csF
ipra_subst csY
ipra_subst csI
ipra_subst csJ
ipra_subst csU
ipra_subst csV

private def csB1 : PTm 2 :=
  qmul (qmul (point (csT (var 1))) (csT (var 1)))
    (qmul (point (csU (var 0) (var 1))) (csU (var 0) (var 1)))

private def csB2 : PTm 2 :=
  qmul (qmul (point (csS (var 1))) (csS (var 1)))
    (qmul (point (csV (var 0) (var 1))) (csV (var 0) (var 1)))

private def csB3 : PTm 2 :=
  qmul (qnegative (qmul (point (csT (var 1))) (csS (var 1))))
    (qmul (point (csU (var 0) (var 1))) (csV (var 0) (var 1)))

private def csB4 : PTm 2 :=
  qmul (qnegative (qmul (point (csS (var 1))) (csT (var 1))))
    (qmul (point (csV (var 0) (var 1))) (csU (var 0) (var 1)))

private theorem cs_param_at (t s F Y i j : PTm n) :
    let z := pairT (pairT t s) (pairT (pairT F Y) (pairT i j))
    (Γ ⊢[PRAAx] csT z ≐ t) ∧ (Γ ⊢[PRAAx] csS z ≐ s) ∧
    (Γ ⊢[PRAAx] csF z ≐ F) ∧ (Γ ⊢[PRAAx] csY z ≐ Y) ∧
    (Γ ⊢[PRAAx] csI z ≐ i) ∧ (Γ ⊢[PRAAx] csJ z ≐ j) := by
  intro z
  have h1 := fst_pair (Γ := Γ) (pairT t s) (pairT (pairT F Y) (pairT i j))
  have h2 := snd_pair (Γ := Γ) (pairT t s) (pairT (pairT F Y) (pairT i j))
  have hFY := (congrFst h2).eqTrans (fst_pair (pairT F Y) (pairT i j))
  have hIJ := (congrSnd h2).eqTrans (snd_pair (pairT F Y) (pairT i j))
  refine ⟨(congrFst h1).eqTrans (fst_pair t s), (congrSnd h1).eqTrans (snd_pair t s),
    (congrFst hFY).eqTrans (fst_pair F Y),
    (congrSnd hFY).eqTrans (snd_pair F Y),
    (congrFst hIJ).eqTrans (fst_pair i j),
    (congrSnd hIJ).eqTrans (snd_pair i j)⟩

private theorem cs_b1_at (r t s F Y i j : PTm n) :
    let z := pairT (pairT t s) (pairT (pairT F Y) (pairT i j))
    Γ ⊢[PRAAx] inst2 csB1 r z ≐ qmul (qmul (point t) t) (qmul (point (cell F r i)) (cell F r i)) := by
  intro z
  obtain ⟨ht, _, hF, _, hi, _⟩ := cs_param_at (Γ := Γ) t s F Y i j
  simp only [csB1, inst2, subst_qmul, subst_point, subst_csT, subst_csU,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact qmul_congr (qmul_congr (point_congr ht) ht)
    (qmul_congr (point_congr (cell_congr hF (.eqRefl r) hi)) (cell_congr hF (.eqRefl r) hi))

private theorem cs_b2_at (r t s F Y i j : PTm n) :
    let z := pairT (pairT t s) (pairT (pairT F Y) (pairT i j))
    Γ ⊢[PRAAx] inst2 csB2 r z ≐ qmul (qmul (point s) s) (qmul (point (cell Y r j)) (cell Y r j)) := by
  intro z
  obtain ⟨_, hs, _, hY, _, hj⟩ := cs_param_at (Γ := Γ) t s F Y i j
  simp only [csB2, inst2, subst_qmul, subst_point, subst_csS, subst_csV,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact qmul_congr (qmul_congr (point_congr hs) hs)
    (qmul_congr (point_congr (cell_congr hY (.eqRefl r) hj)) (cell_congr hY (.eqRefl r) hj))

private theorem cs_b3_at (r t s F Y i j : PTm n) :
    let z := pairT (pairT t s) (pairT (pairT F Y) (pairT i j))
    Γ ⊢[PRAAx] inst2 csB3 r z ≐
      qmul (qnegative (qmul (point t) s)) (qmul (point (cell F r i)) (cell Y r j)) := by
  intro z
  obtain ⟨ht, hs, hF, hY, hi, hj⟩ := cs_param_at (Γ := Γ) t s F Y i j
  simp only [csB3, inst2, subst_qmul, subst_point, GaussianRationalMetric.subst_qnegative,
    subst_csT, subst_csS, subst_csU, subst_csV,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  refine qmul_congr ?_
    (qmul_congr (point_congr (cell_congr hF (.eqRefl r) hi)) (cell_congr hY (.eqRefl r) hj))
  ipra_congr (qnegative (qmul (point (var 0)) (var 1)) : PTm 2) with [ht, hs]
    using [GaussianRationalMetric.subst_qnegative, subst_qmul, subst_point]

private theorem cs_b4_at (r t s F Y i j : PTm n) :
    let z := pairT (pairT t s) (pairT (pairT F Y) (pairT i j))
    Γ ⊢[PRAAx] inst2 csB4 r z ≐
      qmul (qnegative (qmul (point s) t)) (qmul (point (cell Y r j)) (cell F r i)) := by
  intro z
  obtain ⟨ht, hs, hF, hY, hi, hj⟩ := cs_param_at (Γ := Γ) t s F Y i j
  simp only [csB4, inst2, subst_qmul, subst_point, GaussianRationalMetric.subst_qnegative,
    subst_csT, subst_csS, subst_csU, subst_csV,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  refine qmul_congr ?_
    (qmul_congr (point_congr (cell_congr hY (.eqRefl r) hj)) (cell_congr hF (.eqRefl r) hi))
  ipra_congr (qnegative (qmul (point (var 0)) (var 1)) : PTm 2) with [hs, ht]
    using [GaussianRationalMetric.subst_qnegative, subst_qmul, subst_point]

private theorem scaledColumnSum (f : PTm 2) (z c F Y b N M i j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j M)
    (h : Γ ⊢[PRAAx] GaussianRationalFiniteSum.termsEqual f (multiplyBody scalarBody) b z
      (pairT c (scalarData (adjoint F b N) Y i j))) :
    Γ ⊢[PRAAx] sum f b z ≐ qmul c (cell (rightMap (adjoint F b N) Y N b M) i j) :=
  ipra_chain [GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ h, sum_multiply scalarBody c b _,
    qmul_congr (.eqRefl c) (right_map_cell (adjoint F b N) Y N b M i j hi hj).eqSymm]

private theorem scaledColumnTerm (c F Y b N i j r : PTm n)
    (hr : Γ ⊢[PRAAx] lt r b) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] qmul c (qmul (point (cell F r i)) (cell Y r j)) ≐
      inst2 (multiplyBody scalarBody) r (pairT c (scalarData (adjoint F b N) Y i j)) :=
  (qmul_congr (.eqRefl c) ((qmul_congr (adjoint_at _ _ _ _ _ hr hi).eqSymm (.eqRefl _)).eqTrans
    (scalar_body_at _ _ _ _ _).eqSymm)).eqTrans (multiply_body_at scalarBody c r _).eqSymm

private theorem column_cauchy_schwarz_weighted (t s F Y b N M i j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i N)
    (hj : Γ ⊢[PRAAx] lt j M) :
    let EF := cell (rightMap (adjoint F b N) F N b N) i i
    let EY := cell (rightMap (adjoint Y b M) Y M b M) j j
    let P := cell (rightMap (adjoint F b N) Y N b M) i j
    Γ ⊢[PRAAx] positive
      (qadd (qadd (qmul (qmul (point t) t) EF) (qmul (qmul (point s) s) EY))
        (qadd (qmul (qnegative (qmul (point t) s)) P)
              (qmul (qnegative (qmul (point s) t)) (point P)))) := by
  intro EF EY P
  let z := pairT (pairT t s) (pairT (pairT F Y) (pairT i j))
  have hSumPos : Γ ⊢[PRAAx]
      positive (sum (GaussianRationalFiniteSum.addBody
        (GaussianRationalFiniteSum.addBody csB1 csB2)
        (GaussianRationalFiniteSum.addBody csB3 csB4)) b z) := by
    refine positive_sum _ b z ?_
    unfold positiveTerms
    ipra_enter [hr] using [z]
    refine positive_congr (Prf.eqSymm ?_)
      (norm_positive (qsub (qmul (Syn.shift t) (cell (Syn.shift F) (var 0) (Syn.shift i)))
        (qmul (Syn.shift s) (cell (Syn.shift Y) (var 0) (Syn.shift j)))))
    exact (qadd_congr
      (qadd_congr (cs_b1_at (var 0 : PTm (n + 1)) (Syn.shift t) (Syn.shift s) (Syn.shift F)
          (Syn.shift Y) (Syn.shift i) (Syn.shift j))
        (cs_b2_at (var 0 : PTm (n + 1)) (Syn.shift t) (Syn.shift s) (Syn.shift F)
          (Syn.shift Y) (Syn.shift i) (Syn.shift j)))
      (qadd_congr (cs_b3_at (var 0 : PTm (n + 1)) (Syn.shift t) (Syn.shift s) (Syn.shift F)
          (Syn.shift Y) (Syn.shift i) (Syn.shift j))
        (cs_b4_at (var 0 : PTm (n + 1)) (Syn.shift t) (Syn.shift s) (Syn.shift F)
          (Syn.shift Y) (Syn.shift i) (Syn.shift j)))).eqTrans
      (cs_pointwise (Syn.shift t) (Syn.shift s) (cell (Syn.shift F) (var 0) (Syn.shift i))
        (cell (Syn.shift Y) (var 0) (Syn.shift j))).eqSymm
  have hExpand : Γ ⊢[PRAAx]
      sum (GaussianRationalFiniteSum.addBody
        (GaussianRationalFiniteSum.addBody csB1 csB2)
        (GaussianRationalFiniteSum.addBody csB3 csB4)) b z ≐
        qadd (qadd (sum csB1 b z) (sum csB2 b z)) (qadd (sum csB3 b z) (sum csB4 b z)) :=
    (GaussianRationalFiniteSum.sum_add
      (GaussianRationalFiniteSum.addBody csB1 csB2)
      (GaussianRationalFiniteSum.addBody csB3 csB4) b z).eqTrans
      (qadd_congr (GaussianRationalFiniteSum.sum_add csB1 csB2 b z)
        (GaussianRationalFiniteSum.sum_add csB3 csB4 b z))
  have hS1 : Γ ⊢[PRAAx] sum csB1 b z ≐ qmul (qmul (point t) t) EF := by
    refine scaledColumnSum csB1 z _ F F b N N i i hi hi ?_
    ipra_enter [hr] with [hi] using [z, subst_pairT, subst_scalarData, subst_adjoint, subst_point, subst_qmul]
    exact (cs_b1_at (var 0 : PTm (n + 1)) _ _ _ _ _ _).eqTrans (scaledColumnTerm _ _ _ _ _ _ _ _ hr hi)
  have hS2 : Γ ⊢[PRAAx] sum csB2 b z ≐ qmul (qmul (point s) s) EY := by
    refine scaledColumnSum csB2 z _ Y Y b M M j j hj hj ?_
    ipra_enter [hr] with [hj] using [z, subst_pairT, subst_scalarData, subst_adjoint, subst_point, subst_qmul]
    exact (cs_b2_at (var 0 : PTm (n + 1)) _ _ _ _ _ _).eqTrans (scaledColumnTerm _ _ _ _ _ _ _ _ hr hj)
  have hS3 : Γ ⊢[PRAAx] sum csB3 b z ≐ qmul (qnegative (qmul (point t) s)) P := by
    refine scaledColumnSum csB3 z _ F Y b N M i j hi hj ?_
    ipra_enter [hr] with [hi] using [z, subst_pairT, subst_scalarData, subst_adjoint, subst_point, subst_qmul,
      GaussianRationalMetric.subst_qnegative]
    exact (cs_b3_at (var 0 : PTm (n + 1)) _ _ _ _ _ _).eqTrans (scaledColumnTerm _ _ _ _ _ _ _ _ hr hi)
  have hS4 : Γ ⊢[PRAAx] sum csB4 b z ≐ qmul (qnegative (qmul (point s) t)) (point P) := by
    refine (scaledColumnSum csB4 z _ Y F b M N j i hj hi ?_).eqTrans
      (qmul_congr (.eqRefl _) (dot_conj_eq F Y b N M i j hi hj))
    ipra_enter [hr] with [hj] using [z, subst_pairT, subst_scalarData, subst_adjoint, subst_point, subst_qmul,
      GaussianRationalMetric.subst_qnegative]
    exact (cs_b4_at (var 0 : PTm (n + 1)) _ _ _ _ _ _).eqTrans (scaledColumnTerm _ _ _ _ _ _ _ _ hr hj)
  exact positive_congr (hExpand.eqTrans (qadd_congr (qadd_congr hS1 hS2) (qadd_congr hS3 hS4))) hSumPos

open private conjugate from IPRADerivations.Analysis.LinearAlgebra.Gram.GaussianPullback

private theorem point_eq_zero_of_recode_zero {q : PTm n} (h : Γ ⊢[PRAAx] recode q ≐ qzero) :
    Γ ⊢[PRAAx] point q ≐ qzero :=
  ipra_chain [(conjugate q).eqSymm, point_congr h, point_zero]

theorem column_cauchy_schwarz (F Y b N M i j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i N)
    (hj : Γ ⊢[PRAAx] lt j M) :
    Γ ⊢[PRAAx] positive
      (qsub
        (qmul (cell (rightMap (adjoint F b N) F N b N) i i)
              (cell (rightMap (adjoint Y b M) Y M b M) j j))
        (qmul (point (cell (rightMap (adjoint F b N) Y N b M) i j))
              (cell (rightMap (adjoint F b N) Y N b M) i j))) := by
  let EF := cell (rightMap (adjoint F b N) F N b N) i i
  let EY := cell (rightMap (adjoint Y b M) Y M b M) j j
  let P := cell (rightMap (adjoint F b N) Y N b M) i j
  have hEFpos := gram_diag_positive F b N i hi
  have hEFcan : Γ ⊢[PRAAx] canonical EF :=
    canonical_at (rightMap_canonical (adjoint F b N) F N b N) hi hi
  have hEFre := point_eq_of_positive hEFcan hEFpos
  have hWeighted := positive_congr (cs_collect EF EY P hEFre)
    (column_cauchy_schwarz_weighted P EF F Y b N M i j hi hj)
  refine .orE (eq_or_ne EF qzero) ?_ ?_
  · have hPzero : ((EF ≐ qzero) :: Γ) ⊢[PRAAx] P ≐ qzero := by
      have hi' : ((EF ≐ qzero) :: Γ) ⊢[PRAAx] lt i N := hi.wk
      have hj' : ((EF ≐ qzero) :: Γ) ⊢[PRAAx] lt j M := hj.wk
      have hEFz : ((EF ≐ qzero) :: Γ) ⊢[PRAAx] EF ≐ qzero := Prf.hyp0
      have hSum := right_map_cell (adjoint F b N) Y N b M i j hi' hj'
      refine hSum.eqTrans (sum_zero_of_terms scalarBody b _ ?_)
      unfold zeroTerms
      ipra_enter [hr] with [hi', hEFz] using
        [EF, subst_scalarData, subst_adjoint, subst_qzero, subst_rightMap, subst_cell]
      have zeroCell := point_eq_zero_of_recode_zero (coded_isometry_zero_of_zero_diag hEFz hr hi')
      exact ipra_chain [scalar_body_at _ _ _ _ _,
        qmul_congr ((adjoint_at _ _ _ _ _ hr hi').eqTrans zeroCell) (.eqRefl _), qmul_zero_left _]
    have hSubZero : ((EF ≐ qzero) :: Γ) ⊢[PRAAx]
        qsub (qmul EF EY) (qmul (point P) P) ≐ qzero := by
      have hE : ((EF ≐ qzero) :: Γ) ⊢[PRAAx] EF ≐ qzero := Prf.hyp0
      ipra_gauss_eq with [hE, hPzero]
    exact positive_congr hSubZero.eqSymm positive_zero
  · exact positive_cancel_left hEFcan.wk (qsub_canonical _ _) hEFpos.wk Prf.hyp0 hWeighted.wk

#print axioms gram_diag_positive
#print axioms column_cauchy_schwarz

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadCodedShellBounds
