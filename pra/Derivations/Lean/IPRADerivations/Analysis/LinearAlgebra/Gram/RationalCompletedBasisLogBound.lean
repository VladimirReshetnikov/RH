import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrthogonalBasis
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalGramLogBound
import IPRADerivations.Core.EvalTactics

/-!
# Logarithmic determinant bound for a completed basis

Start with `r₀` columns and complete them by selecting standard basis vectors.
The initial and added columns may have different bounds on their squared norms.
Count the two groups separately when estimating the Gram determinant.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.Analysis.RationalOrthogonalBasis

open_ipra
open LeanProofs.IPRA (one)
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open RationalArgmin (rationalLE rationalEq subst_rationalLE)
open RationalBlockMatrices (subMat)
open RationalDeterminantGramMatrix (gramMatrix subst_gramMatrix)
open RationalDivision (rationalEq_of_eq rationalEq_symm rationalEq_trans)
open RationalMatrixAlgebra
  (isLt condVal subst_isLt subst_condVal isLt_of_lt isLt_of_le condVal_one condVal_zero
   identityMat matEq subst_matEq matEq_trans matEq_of_eq)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalSymmetricFactorization (symmetric subst_symmetric positivePivots subst_positivePivots)
open RationalPositiveDefiniteInverse (quadForm quadForm_congr_vec stdBasisVec bilinearForm_stdBasisVec)
open RationalMatrixTraceAndProjectors (metricGram subst_metricGram)
open RationalPrimeValuation (nonzero)
open RationalSupMetric (numeratorOf denominatorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Packed two-cohort parameters `(r₀, ((a₁, d₁), (a₂, d₂)))` for `GramLogBound` column bounds. -/
def twoCohortParam (r₀ a₁ d₁ a₂ d₂ : PTm n) : PTm n :=
  pairT r₀ (pairT (pairT a₁ d₁) (pairT a₂ d₂))

ipra_subst twoCohortParam [subst_pairT]

/-- Numerator body `i < r₀ ↦ a₁`, `r₀ ≤ i ↦ a₂` relative to `y = twoCohortParam r₀ a₁ d₁ a₂ d₂`. -/
def twoCohortNumBody : PTm 2 :=
  condVal (isLt (var 0) (fstT (var 1))) (fstT (fstT (sndT (var 1)))) (fstT (sndT (sndT (var 1))))

/-- Denominator body `i < r₀ ↦ d₁`, `r₀ ≤ i ↦ d₂` relative to `y = twoCohortParam r₀ a₁ d₁ a₂ d₂`. -/
def twoCohortDenBody : PTm 2 :=
  condVal (isLt (var 0) (fstT (var 1))) (sndT (fstT (sndT (var 1)))) (sndT (sndT (sndT (var 1))))

private theorem subst_ratio {k n : ℕ} (σ : Fin n → PTm k) (A B : PTm n) :
    Syn.subst σ (RationalGramBound.ratio A B) =
      RationalGramBound.ratio (Syn.subst σ A) (Syn.subst σ B) := by
  unfold RationalGramBound.ratio
  rw [RationalIntegerNormalization.subst_normalize]
  simp only [ZT.subst, ZT.ofNat, PTm.subst_zero]

private theorem inst2_ratioBody (a d : PTm 2) (i y : PTm n) :
    inst2 (RationalGramColumnBound.ratioBody a d) i y =
      RationalGramBound.ratio (inst2 a i y) (inst2 d i y) := by
  unfold RationalGramColumnBound.ratioBody RationalGramBound.ratio
  rw [inst2, RationalIntegerNormalization.subst_normalize]
  simp only [ZT.ofNat, ZT.subst, subst_inst2, PTm.subst_zero,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]

private theorem ratio_congr {A A' B B' : PTm n}
    (hA : Γ ⊢[PRAAx] A ≐ A') (hB : Γ ⊢[PRAAx] B ≐ B') :
    Γ ⊢[PRAAx] RationalGramBound.ratio A B ≐ RationalGramBound.ratio A' B' := by
  ipra_congr (RationalGramBound.ratio (var 0) (var 1) : PTm 2)
    with [hA, hB] using [subst_ratio]

private theorem twoCohortNumBody_at (i r₀ a₁ d₁ a₂ d₂ : PTm n) :
    Γ ⊢[PRAAx] inst2 twoCohortNumBody i (twoCohortParam r₀ a₁ d₁ a₂ d₂) ≐
      condVal (isLt i r₀) a₁ a₂ := by
  ipra_eval [twoCohortNumBody, twoCohortParam, subst_condVal, subst_isLt]

private theorem twoCohortDenBody_at (i r₀ a₁ d₁ a₂ d₂ : PTm n) :
    Γ ⊢[PRAAx] inst2 twoCohortDenBody i (twoCohortParam r₀ a₁ d₁ a₂ d₂) ≐
      condVal (isLt i r₀) d₁ d₂ := by
  ipra_eval [twoCohortDenBody, twoCohortParam, subst_condVal, subst_isLt]

private theorem twoCohortNumBody_lt {i r₀ a₁ d₁ a₂ d₂ : PTm n}
    (hi : Γ ⊢[PRAAx] lt i r₀) :
    Γ ⊢[PRAAx] inst2 twoCohortNumBody i (twoCohortParam r₀ a₁ d₁ a₂ d₂) ≐ a₁ :=
  (twoCohortNumBody_at i r₀ a₁ d₁ a₂ d₂).eqTrans (condVal_one (isLt_of_lt hi))

private theorem twoCohortNumBody_ge {i r₀ a₁ d₁ a₂ d₂ : PTm n}
    (hi : Γ ⊢[PRAAx] le r₀ i) :
    Γ ⊢[PRAAx] inst2 twoCohortNumBody i (twoCohortParam r₀ a₁ d₁ a₂ d₂) ≐ a₂ :=
  (twoCohortNumBody_at i r₀ a₁ d₁ a₂ d₂).eqTrans (condVal_zero (isLt_of_le hi))

private theorem twoCohortDenBody_lt {i r₀ a₁ d₁ a₂ d₂ : PTm n}
    (hi : Γ ⊢[PRAAx] lt i r₀) :
    Γ ⊢[PRAAx] inst2 twoCohortDenBody i (twoCohortParam r₀ a₁ d₁ a₂ d₂) ≐ d₁ :=
  (twoCohortDenBody_at i r₀ a₁ d₁ a₂ d₂).eqTrans (condVal_one (isLt_of_lt hi))

private theorem twoCohortDenBody_ge {i r₀ a₁ d₁ a₂ d₂ : PTm n}
    (hi : Γ ⊢[PRAAx] le r₀ i) :
    Γ ⊢[PRAAx] inst2 twoCohortDenBody i (twoCohortParam r₀ a₁ d₁ a₂ d₂) ≐ d₂ :=
  (twoCohortDenBody_at i r₀ a₁ d₁ a₂ d₂).eqTrans (condVal_zero (isLt_of_le hi))

/-- Splitting a finite product `∏_{i < r₀ + g} f(i, y)` into two constant-value cohorts `v₁^{r₀} * v₂^g`. -/
theorem natProd_split_const (f : PTm 2) (r₀ g v₁ v₂ y : PTm n)
    (h1 : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift r₀) ⟶
      inst2 f (var 0) (Syn.shift y) ≐ Syn.shift v₁))
    (h2 : Γ ⊢[PRAAx] .all (le (Syn.shift r₀) (var 0) ⟶
      inst2 f (var 0) (Syn.shift y) ≐ Syn.shift v₂)) :
    Γ ⊢[PRAAx] RationalGramColumnBound.natProd f (r₀ + g) y ≐ pw v₁ r₀ * pw v₂ g := by
  refine (prod_split_at f r₀ g y).eqTrans (congrMul (prod_const_of f r₀ v₁ y h1)
    (prod_const_of (offB f) g v₂ (pairT r₀ y) ?_))
  ipra_enter [_hi] with [h2] using [subst_pairT, subst_inst2, Syn.subst_subst]
  ipra_scope i _ _ shifting [r₀, y]
  refine (inst2_offB_pair f i r₀' y').eqTrans ?_
  ipra_elim h2 at (r₀' + i) with [le_add_right r₀' i] using
    [r₀', y', Syn.shift, subst_inst2, Syn.subst_subst]

/-- Two-cohort diagonal entry bounds for `gramMatrix G (completeBasis G V₀ m r₀) m`. -/
theorem completeBasis_diag_caps_two_cohort (G V₀ m r₀ a₁ d₁ a₂ d₂ : PTm n)
    (hGsym : Γ ⊢[PRAAx] symmetric G m) (hGpos : Γ ⊢[PRAAx] positivePivots G m)
    (hPos0 : Γ ⊢[PRAAx] positivePivots (metricGram G V₀ m r₀) r₀)
    (hV₀Cap : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift r₀) ⟶
      rationalLE (quadForm (Syn.shift G) (colVec (Syn.shift V₀) (Syn.shift m) (var 0)) (Syn.shift m))
        (Syn.shift (RationalGramBound.ratio a₁ d₁))))
    (hGCap : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift m) ⟶
      rationalLE (cell (Syn.shift G) (var 0) (var 0))
        (Syn.shift (RationalGramBound.ratio a₂ d₂)))) :
    Γ ⊢[PRAAx] RationalPositiveDefiniteHadamard.gramDiagonalCaps
      (RationalGramColumnBound.ratioBody twoCohortNumBody twoCohortDenBody)
      (gramMatrix G (completeBasis G V₀ m r₀) m) m
      (twoCohortParam r₀ a₁ d₁ a₂ d₂) := by
  unfold RationalPositiveDefiniteHadamard.gramDiagonalCaps
  ipra_enter [hi] with [hGsym, hGpos, hPos0, hGCap] using
    [subst_gramMatrix, subst_completeBasis, subst_twoCohortParam, subst_symmetric,
      subst_positivePivots, subst_metricGram, subst_rationalLE, subst_cell, subst_ratio]
  ipra_scope i _ Δ shifting [G₁ := G, V₀₁ := V₀, m₁ := m, r₀₁ := r₀,
    a₁₁ := a₁, d₁₁ := d₁, a₂₁ := a₂, d₂₁ := d₂]
  let B₁ := completeBasis G₁ V₀₁ m₁ r₀₁
  let gain₁ := completeBasisGain G₁ V₀₁ m₁ r₀₁
  let idx₁ := completeBasisIdx G₁ V₀₁ m₁ r₀₁
  let y₁ := twoCohortParam r₀₁ a₁₁ d₁₁ a₂₁ d₂₁
  rw [inst2_ratioBody]
  have hRK := completeBasis_rank_eq_m G₁ V₀₁ m₁ r₀₁ hGsym hGpos hPos0
  have hM : Δ ⊢[PRAAx] m₁ ≐ r₀₁ + gain₁ := hRK.andE₂.andE₁
  have hSub : Δ ⊢[PRAAx] matEq (subMat B₁ zero zero m₁ r₀₁) V₀₁ m₁ r₀₁ := hRK.andE₂.andE₂.andE₂.andE₁
  have hIdx : Δ ⊢[PRAAx] absorbIdxMatch B₁ (identityMat m₁) m₁ r₀₁ idx₁ gain₁ m₁ :=
    hRK.andE₂.andE₂.andE₂.andE₂
  have hDiagEq := metricGram_diag_eq_quadForm G₁ B₁ m₁ m₁ i hi
  refine .orE (lt_or_le i r₀₁) ?_ ?_
  · let Δ₁ := lt i r₀₁ :: Δ
    have hiR₀ : Δ₁ ⊢[PRAAx] lt i r₀₁ := Prf.hyp0
    have hColEq : Δ₁ ⊢[PRAAx] matEq (colVec B₁ m₁ i) (colVec V₀₁ m₁ i) m₁ one :=
      colVec_eq_subMat_colVec hSub.wk hiR₀
    have hQF : Δ₁ ⊢[PRAAx] rationalEq (cell (gramMatrix G₁ B₁ m₁) i i)
        (quadForm G₁ (colVec V₀₁ m₁ i) m₁) :=
      rationalEq_trans hDiagEq.wk (quadForm_congr_vec hColEq)
    have hBound : Δ₁ ⊢[PRAAx] rationalLE (quadForm G₁ (colVec V₀₁ m₁ i) m₁)
        (RationalGramBound.ratio a₁₁ d₁₁) := by
      have hAll := ((hV₀Cap.allOpen.wk (ψ := lt i m₁)).wk (ψ := lt i r₀₁)).impE hiR₀
      simpa only [Δ₁, Δ, G₁, V₀₁, m₁, r₀₁, a₁₁, d₁₁, i, Syn.shift, subst_ratio] using hAll
    have hRatio : Δ₁ ⊢[PRAAx] RationalGramBound.ratio (inst2 twoCohortNumBody i y₁)
        (inst2 twoCohortDenBody i y₁) ≐ RationalGramBound.ratio a₁₁ d₁₁ :=
      ratio_congr (twoCohortNumBody_lt hiR₀) (twoCohortDenBody_lt hiR₀)
    exact rationalLE_of_rationalEq (rationalEq_symm hQF) (rationalEq_of_eq hRatio.eqSymm) hBound
  · let Δ₂ := le r₀₁ i :: Δ
    have hge : Δ₂ ⊢[PRAAx] le r₀₁ i := Prf.hyp0
    let s : PTm (n + 1) := PTm.monus i r₀₁
    have hiSum : Δ₂ ⊢[PRAAx] lt i (r₀₁ + gain₁) := lt_congr (.eqRefl i) hM.wk hi.wk
    have hsLt : Δ₂ ⊢[PRAAx] lt s gain₁ := Order.monus_lt_of_le_of_lt_add hge hiSum
    have hiEq : Δ₂ ⊢[PRAAx] i ≐ r₀₁ + s := eq_add_of_le hge
    have hAt : Δ₂ ⊢[PRAAx] lt (cell idx₁ zero s) m₁ ⋏
        matEq (colVec B₁ m₁ (r₀₁ + s)) (colVec (identityMat m₁) m₁ (cell idx₁ zero s)) m₁ one := by
      ipra_elim (hIdx.wk (ψ := le r₀₁ i)) at s with [hsLt] using
        [absorbIdxMatch, subst_cell, subst_matEq, subst_colVec, PTm.subst_zero, PTm.subst_succ]
    let j : PTm (n + 1) := cell idx₁ zero s
    have hjLt : Δ₂ ⊢[PRAAx] lt j m₁ := hAt.andE₁
    have hColAdd : Δ₂ ⊢[PRAAx] matEq (colVec B₁ m₁ i) (colVec B₁ m₁ (r₀₁ + s)) m₁ one := by
      apply matEq_of_eq
      ipra_congr (colVec (var 0) (var 1) (var 2) : PTm 3)
        with [.eqRefl B₁, .eqRefl m₁, hiEq] using [subst_colVec]
    have hColStd : Δ₂ ⊢[PRAAx] matEq (colVec B₁ m₁ i) (stdBasisVec m₁ j) m₁ one :=
      ipra_chain matEq_trans [hColAdd, hAt.andE₂, colVec_identityMat_eq_stdBasisVec m₁ j hjLt]
    have hQeq : Δ₂ ⊢[PRAAx] rationalEq (cell (gramMatrix G₁ B₁ m₁) i i) (cell G₁ j j) :=
      ipra_chain rationalEq_trans [hDiagEq.wk, quadForm_congr_vec hColStd,
        bilinearForm_stdBasisVec G₁ m₁ j j hjLt hjLt]
    have hBound : Δ₂ ⊢[PRAAx] rationalLE (cell G₁ j j) (RationalGramBound.ratio a₂₁ d₂₁) := by
      ipra_elim (hGCap.wk (ψ := le r₀₁ i)) at j with [hjLt] using
        [Δ₂, Δ, i, G₁, m₁, a₂₁, d₂₁, subst_rationalLE, subst_cell, subst_ratio,
          Syn.shift, Syn.subst_subst, Syn.up_succ, Syn.inst_succ, Syn.subst_id]
    have hRatio : Δ₂ ⊢[PRAAx] RationalGramBound.ratio (inst2 twoCohortNumBody i y₁)
        (inst2 twoCohortDenBody i y₁) ≐ RationalGramBound.ratio a₂₁ d₂₁ :=
      ratio_congr (twoCohortNumBody_ge hge) (twoCohortDenBody_ge hge)
    exact rationalLE_of_rationalEq (rationalEq_symm hQeq) (rationalEq_of_eq hRatio.eqSymm) hBound

/-- Certified logarithmic Gram determinant bound (`D · log|det(Bᵀ G B)| ≤ γ` and `det B ≠ 0`) for
the completed full-rank auxiliary basis `B = completeBasis G V₀ m r₀`, separating the initial `r₀`
columns bounded by `a₁ / d₁` from the `m - r₀` fallback columns bounded by `a₂ / d₂`. -/
theorem completeBasis_gram_log_under (G V₀ m r₀ a₁ d₁ a₂ d₂ D : PTm n) (α₁ α₂ γ : ZT n)
    (hD : Γ ⊢[PRAAx] le one D)
    (hGsym : Γ ⊢[PRAAx] symmetric G m) (hGpos : Γ ⊢[PRAAx] positivePivots G m)
    (hPos0 : Γ ⊢[PRAAx] positivePivots (metricGram G V₀ m r₀) r₀)
    (hV₀Cap : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift r₀) ⟶
      rationalLE (quadForm (Syn.shift G) (colVec (Syn.shift V₀) (Syn.shift m) (var 0)) (Syn.shift m))
        (Syn.shift (RationalGramBound.ratio a₁ d₁))))
    (hGCap : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift m) ⟶
      rationalLE (cell (Syn.shift G) (var 0) (var 0))
        (Syn.shift (RationalGramBound.ratio a₂ d₂))))
    (hRate1 : Γ ⊢[PRAAx] RationalLogarithmRate.under a₁ d₁ D α₁)
    (hRate2 : Γ ⊢[PRAAx] RationalLogarithmRate.under a₂ d₂ D α₂)
    (hγ : Γ ⊢[PRAAx] zle (ZT.ofNat r₀ * α₁ + ZT.ofNat (PTm.monus m r₀) * α₂) γ) :
    let B := completeBasis G V₀ m r₀
    let Q := determinant (gramMatrix G B m) m
    Γ ⊢[PRAAx] nonzero (determinant B m) ⋏ nonzero Q ⋏
      RationalLogarithmRate.under (zabs (numeratorOf Q)) (denominatorOf Q) D γ := by
  intro B Q
  let y := twoCohortParam r₀ a₁ d₁ a₂ d₂
  let gain := completeBasisGain G V₀ m r₀
  have hBnz := completeBasis_nonzero_det G V₀ m r₀ hGsym hGpos hPos0
  have hCaps := completeBasis_diag_caps_two_cohort G V₀ m r₀ a₁ d₁ a₂ d₂ hGsym hGpos hPos0 hV₀Cap hGCap
  have hd : Γ ⊢[PRAAx] RationalGramColumnBound.positiveDens twoCohortDenBody m y := by
    have hd₁ := hRate1.andE₁.andE₂
    have hd₂ := hRate2.andE₁.andE₂
    ipra_enter [_hi] with [hd₁, hd₂] using [y, subst_twoCohortParam]
    refine .orE (lt_or_le (var 0) (Syn.shift r₀)) ?_ ?_
    · exact le_congr (.eqRefl one) (twoCohortDenBody_lt Prf.hyp0).eqSymm hd₁.wk
    · exact le_congr (.eqRefl one) (twoCohortDenBody_ge Prf.hyp0).eqSymm hd₂.wk
  have hRK := completeBasis_rank_eq_m G V₀ m r₀ hGsym hGpos hPos0
  have hM : Γ ⊢[PRAAx] m ≐ r₀ + gain := hRK.andE₂.andE₁
  have hGainEq := (congrMonus hM (.eqRefl r₀)).eqTrans (add_monus' gain r₀)
  have hNumEq := (congrAp2 (prodF twoCohortNumBody) hM (.eqRefl y)).eqTrans
    (natProd_split_const twoCohortNumBody r₀ gain a₁ a₂ y
      (by ipra_enter [hi] using [y, subst_twoCohortParam]; exact twoCohortNumBody_lt hi)
      (by ipra_enter [hi] using [y, subst_twoCohortParam]; exact twoCohortNumBody_ge hi))
  have hDenEq := (congrAp2 (prodF twoCohortDenBody) hM (.eqRefl y)).eqTrans
    (natProd_split_const twoCohortDenBody r₀ gain d₁ d₂ y
      (by ipra_enter [hi] using [y, subst_twoCohortParam]; exact twoCohortDenBody_lt hi)
      (by ipra_enter [hi] using [y, subst_twoCohortParam]; exact twoCohortDenBody_ge hi))
  have hP1 := RationalLogarithmRate.power r₀ hD hRate1
  have hP2 := RationalLogarithmRate.power gain hD hRate2
  have hProd := RationalLogarithmRate.product hD hP1 hP2
  have hAlphaEq : Γ ⊢[PRAAx] ZT.eq (ZT.ofNat r₀ * α₁ + ZT.ofNat gain * α₂)
      (ZT.ofNat r₀ * α₁ + ZT.ofNat (PTm.monus m r₀) * α₂) := by
    have eg := natEq hGainEq
    apply ZT.derive
    simp only [ZT.toZ_add, ZT.toZ_mul, ZT.toZ_ofNat]
    rw [eg]
  have hRate := RationalLogarithmRate.under_congr hD hNumEq.eqSymm hDenEq.eqSymm (.eqRefl D) hAlphaEq hProd
  have hGram := RationalGramLogBound.symmetric_positive_gram_under
    twoCohortNumBody twoCohortDenBody G B m y D
    (ZT.ofNat r₀ * α₁ + ZT.ofNat (PTm.monus m r₀) * α₂) γ
    hD hGsym hGpos hBnz hd hCaps hRate hγ
  exact .andI hBnz hGram

end LeanProofs.IPRA.Analysis.RationalOrthogonalBasis
