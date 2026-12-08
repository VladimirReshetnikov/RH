import IPRADerivations.AnalyticNumberTheory.GRH.Completion.ChartRecentringExpansion
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.WideCapOverlap

/-!
# The recentring reduced to the head of the recentred polynomial

Notation as in `WideCapOverlap` and `ChartRecentringExpansion`: `F_M` is the Taylor polynomial of
degree `d` of the window `M` at the datum `y`, `F'_M` the one of degree `d'` at the datum `y'`,
`r_i` the recentred coefficients of `F_M` and `T_h(v) = ∑_{h ≤ i ≤ d} r_i v^i`. Put

  `H_(d')(v) = ∑_{i ≤ d'} r_i v^i`                                           (`headValue`).

Proved here, as object derivations for free terms:

* `chart_split`: `∑_{i ≤ d} r_i v^i = H_(d')(v) + T_(d'+1)(v)` for `d' ≤ d`;
* `chart_head_tail`: hence, with `ChartRecentringExpansion.chart_expansion`,
  `F_M((4+v)/8) = H_(d')(v) + T_(d'+1)(v)`;
* `recentring_of_kernel`: `WideCapOverlap.chartRecentring` follows from `kernelRecentring`, the
  statement `|F'_M(v/8) - H_(d')(v)| ≤ 2^-(k+3)` for every `|v| ≤ 1`, when `d' ≤ d`. Indeed
  `F'_M(v/8) + T_(d'+1)(v) - F_M((4+v)/8) = F'_M(v/8) - H_(d')(v)` exactly.

So the exact binomial expansion, the first of the two claims inside `chartRecentring`, is proved, and
what remains of the recentring is `kernelRecentring` alone.

Not proved here: `kernelRecentring` (a hypothesis of `recentring_of_kernel`, see the module doc of
`ChartRecentringCoefficients` for its further reduction), and the displayed order relation `d' ≤ d`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.ChartRecentringHead

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit subst_unit)
open GaussianDominantPairAlgebra (radiusPoint subst_radiusPoint)
open GaussianRationalHorner (qadd qmul canonical evaluate represents canonical_unique represents_congr qadd_represents
  subst_qmul subst_qadd subst_evaluate)
open GaussianRationalL1 (rawDen rawGaussian raw_den_positive raw_represents)
open GaussianRationalMetric (bounded distanceBounded qsub qsub_canonical qsub_represents subst_bounded
  subst_distanceBounded)
open GaussianRationalSyntheticDivision (qadd_congr qsub_congr rescale_to)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalFiniteSum (sum subst_sum termsEqual subst_termsEqual)
open GaussianRationalFiniteProduct (offset_at)
open PrimeRemainderLaplaceCoefficientBuffer (buffer subst_buffer)
open WideCapTruncation (tailValue tailBody tailData tail_body_at subst_tailData subst_tailValue)
open WideCapOverlap (chartRecentring subst_chartRecentring)
open ChartRecentringBinomial (chartPoint)
open ChartRecentringExpansion (chart_expansion tail_term_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### Head and tail -/

/-- The head `H_(d')(v) = ∑_{i ≤ d'} r_i v^i` of the recentred polynomial of degree `d`. -/
def headValue (weight argument : PTm 2) (M d d' y v : PTm n) : PTm n :=
  sum (tailBody weight argument) (succ d') (tailData zero v d M y)
ipra_subst headValue [subst_sum,subst_tailData]

theorem tail_shift_entry (weight argument : PTm 2) (M d d' y v j : PTm n) :
    Γ ⊢[PRAAx] inst2 (offB (tailBody weight argument)) j (pairT (succ d') (tailData zero v d M y)) ≐
      inst2 (tailBody weight argument) j (tailData (succ d') v d M y) :=
  (offset_at _ _ _ _).eqTrans ((tail_body_at weight argument zero v d M y (succ d'+j)).eqTrans
    ((tail_term_congr weight argument M d y v (zero_add _)).eqTrans
      (tail_body_at weight argument (succ d') v d M y j).eqSymm))

/-- `∑_{i ≤ d} r_i v^i = H_(d')(v) + T_(d'+1)(v)` for `d' ≤ d`. -/
theorem chart_split (weight argument : PTm 2) (M d d' y v : PTm n) (h : Γ ⊢[PRAAx] le d' d) :
    Γ ⊢[PRAAx] tailValue weight argument M d zero y v ≐
      qadd (headValue weight argument M d d' y v) (tailValue weight argument M d (succ d') y v) := by
  let K := monus (succ d) (succ d')
  have entries : Γ ⊢[PRAAx] termsEqual (offB (tailBody weight argument)) (tailBody weight argument) K
      (pairT (succ d') (tailData zero v d M y)) (tailData (succ d') v d M y) := by
    unfold termsEqual
    ipra_enter [hj] using [subst_pairT,subst_tailData,Syn.subst_shift,Syn.shift_subst]
    exact tail_shift_entry weight argument _ _ _ _ _ (var 0)
  have hs : Γ ⊢[PRAAx] le (succ d') (succ d) := Common.lt_succ_of_le h
  exact (GaussianRationalFiniteSum.sum_index_congr _ ((monus_zero _).eqTrans (eq_add_of_le hs)) (.eqRefl _)).eqTrans
    ((GaussianRationalMatrixFiniteSums.sum_split _ (succ d') K _).eqTrans
      (qadd_congr (.eqRefl _) (GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ entries)))

/-- `F_M((4+v)/8) = H_(d')(v) + T_(d'+1)(v)` for `d' ≤ d`. -/
theorem chart_head_tail (weight argument : PTm 2) (M d d' y v : PTm n) (h : Γ ⊢[PRAAx] le d' d) :
    Γ ⊢[PRAAx] evaluate (buffer weight argument d M y) (chartPoint v) ≐
      qadd (headValue weight argument M d d' y v) (tailValue weight argument M d (succ d') y v) :=
  (chart_expansion weight argument M d y v).eqTrans (chart_split weight argument M d d' y v h)

/-! ### The recentring from the head -/

/-- `(X + T) - (H + T) = X - H`. -/
theorem qsub_add_right (X H T : PTm n) : Γ ⊢[PRAAx] qsub (qadd X T) (qadd H T) ≐ qsub X H := by
  let E := rawDen X*rawDen H*rawDen T
  have d : Γ ⊢[PRAAx] le one E := GaussianRationalHorner.positive_product _ _
    (GaussianRationalHorner.positive_product _ _ (raw_den_positive X) (raw_den_positive H)) (raw_den_positive T)
  have hX := rescale_to X (rawGaussian X) (rawDen X) (rawDen H*rawDen T) E (raw_represents (Γ := Γ) X)
    (by unfold E; ipra_ring)
  have hH := rescale_to H (rawGaussian H) (rawDen H) (rawDen X*rawDen T) E (raw_represents (Γ := Γ) H)
    (by unfold E; ipra_ring)
  have hT := rescale_to T (rawGaussian T) (rawDen T) (rawDen X*rawDen H) E (raw_represents (Γ := Γ) T)
    (by unfold E; ipra_ring)
  have left := qsub_represents _ _ _ _ E d (qadd_represents _ _ _ _ E d hX hT) (qadd_represents _ _ _ _ E d hH hT)
  have right := qsub_represents _ _ _ _ E d hX hH
  apply canonical_unique _ _ _ _ (qsub_canonical _ _) (qsub_canonical _ _) d (hrv := right)
  apply represents_congr (.eqRefl _) (hAB := .eqRefl _) (h := left)
  apply GaussianRootAlgebra.equal_of_values
  all_goals simp only [GaussianRootAlgebra.re_sub,GaussianRootAlgebra.im_sub,GaussianRootAlgebra.re_add,
    GaussianRootAlgebra.im_add]; ring

/-- The kernel recentring (named statement): for every `v` with `|v| ≤ 1`,
`|F'_M(v/8) - H_(d')(v)| ≤ 2^-(k+3)`, where `F'_M` is the Taylor polynomial of degree `d'` of the
window `M` at the datum `y'` and `H_(d')` the head of degree `d'` of the recentred Taylor polynomial
of degree `d` at the datum `y`. -/
def kernelRecentring (weight argument : PTm 2) (M d d' y y' k : PTm n) : Fm PTm n := .all
  (bounded (var 0) one one ⟶
    distanceBounded
      (evaluate (buffer weight argument (Syn.shift d') (Syn.shift M) (Syn.shift y')) (qmul (radiusPoint one (num 8)) (var 0)))
      (headValue weight argument (Syn.shift M) (Syn.shift d) (Syn.shift d') (Syn.shift y) (var 0))
      one (unit (succ (Syn.shift k+two))))
ipra_subst kernelRecentring [Syn.shift_subst,Syn.subst_shift]

theorem kernel_at (weight argument : PTm 2) (M d d' y y' k v : PTm n)
    (h : Γ ⊢[PRAAx] kernelRecentring weight argument M d d' y y' k) (hv : Γ ⊢[PRAAx] bounded v one one) :
    Γ ⊢[PRAAx] distanceBounded (evaluate (buffer weight argument d' M y') (qmul (radiusPoint one (num 8)) v))
      (headValue weight argument M d d' y v) one (unit (succ (k+two))) := by
  ipra_elim h at v with [hv] using [kernelRecentring]

theorem recentring_point (weight argument : PTm 2) (M d d' y y' k v : PTm n) (h : Γ ⊢[PRAAx] le d' d)
    (kernel : Γ ⊢[PRAAx] distanceBounded (evaluate (buffer weight argument d' M y') (qmul (radiusPoint one (num 8)) v))
      (headValue weight argument M d d' y v) one (unit (succ (k+two)))) :
    Γ ⊢[PRAAx] distanceBounded
      (qadd (evaluate (buffer weight argument d' M y') (qmul (radiusPoint one (num 8)) v))
        (tailValue weight argument M d (succ d') y v))
      (evaluate (buffer weight argument d M y) (qmul (radiusPoint one (num 8)) (qadd (radiusPoint (num 8) two) v)))
      one (unit (succ (k+two))) := by
  have split := chart_head_tail weight argument M d d' y v h
  have e : Γ ⊢[PRAAx] qsub (evaluate (buffer weight argument d' M y') (qmul (radiusPoint one (num 8)) v))
        (headValue weight argument M d d' y v) ≐
      qsub (qadd (evaluate (buffer weight argument d' M y') (qmul (radiusPoint one (num 8)) v))
          (tailValue weight argument M d (succ d') y v))
        (evaluate (buffer weight argument d M y) (qmul (radiusPoint one (num 8)) (qadd (radiusPoint (num 8) two) v))) :=
    (qsub_add_right _ _ _).eqSymm.eqTrans (qsub_congr (.eqRefl _) split.eqSymm)
  exact bound_congr e (.eqRefl _) (.eqRefl _) kernel

/-- The recentring of `WideCapOverlap` from the kernel recentring, for `d' ≤ d`. -/
theorem recentring_of_kernel (weight argument : PTm 2) (M d d' y y' k : PTm n) (h : Γ ⊢[PRAAx] le d' d)
    (kernel : Γ ⊢[PRAAx] kernelRecentring weight argument M d d' y y' k) :
    Γ ⊢[PRAAx] chartRecentring weight argument M d d' y y' k := by
  unfold chartRecentring
  ipra_enter [hv] with [h,kernel] using [subst_kernelRecentring,subst_buffer,subst_radiusPoint,subst_unit,
    subst_tailValue,PTm.subst_num]
  exact recentring_point weight argument _ _ _ _ _ _ (var 0) h (kernel_at weight argument _ _ _ _ _ _ (var 0) kernel hv)

#print axioms chart_head_tail
#print axioms recentring_of_kernel

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.ChartRecentringHead
