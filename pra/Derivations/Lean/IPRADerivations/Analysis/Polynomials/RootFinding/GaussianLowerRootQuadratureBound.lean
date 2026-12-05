import IPRADerivations.Analysis.Euler.CompactExhaustion.Tails.GaussianEulerCompactLowerTail
import IPRADerivations.Analysis.Polynomials.RootFinding.GaussianScaledLowerRootQuadrature

/-!
# Reusing the original lower-root partition for an actual evaluator

Only the evaluator and its fixed data vary. All original root-grid
codes, cutF partition, weights, panel widths and block conversions are
unchanged. Actual uniform row bounds imply the original finite weighted
quadrature bound through the existing block/sum theorems. There is no
new recursor, geometry proof, integral or output-name premise.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace LeanProofs.IPRA.Analysis.GaussianLowerRootQuadratureBound

open_ipra
open GaussianEulerLowerTailRootGrid (rootDenominator rootNumerator timeNumerator timeDenominator)
open GaussianEulerLowerTailPartition (cutF cutData offset offset_at panelWidth totalWidth root_right_guard uniform_panel_width grouped_original_quadrature)
open GaussianEulerLowerTailRowBound (stepScale right_width)
open GaussianCompactRiemannName (sampleBody sampleData quadrature sample_body_at)
open GaussianUniformFiniteSumBound (summandsBounded uniform_sum_bound)
open GaussianRationalFiniteSum (sum sum_index_congr multiplyBody multiply_body_at)
open GaussianPartitionedFiniteSum (block blockBody block_at)
open GaussianRationalHorner (qmul positive_product)
open GaussianRationalMetric (bounded)
open GaussianRationalReciprocal (bound_congr)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianEulerCompactLowerTail (subst_rootDenominator subst_rootNumerator subst_timeDenominator subst_timeNumerator)
open GaussianEulerLowerTailPartition (subst_panelWidth)

variable {n : ℕ} {Γ : List (Fm PTm n)}

attribute [local simp] subst_rootDenominator subst_rootNumerator subst_timeNumerator subst_timeDenominator

export GaussianScaledLowerRootQuadrature
  (gridData subst_gridData weightedPoint subst_weightedPoint originalQuadrature
   weightedPanelBody panelData subst_panelData weighted_panel_at weighted_sum literal_panel_row)

def panelRows (F : PR 3) (s H p q k R L x : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift H) ⟶ summandsBounded (offB (sampleBody F))
    (panelWidth (var 0) (Syn.shift H) (Syn.shift p) (Syn.shift q) (succ (Syn.shift k)))
    (pairT (offset (var 0) (Syn.shift H) (Syn.shift p) (Syn.shift q) (succ (Syn.shift k)))
      (gridData (Syn.shift s) (Syn.shift H) (Syn.shift p) (Syn.shift q) (Syn.shift k) (Syn.shift R) (Syn.shift x)))
    (GaussianEulerLowerBlockWeight.rowNumerator (rootDenominator (Syn.shift H) (Syn.shift q) (succ (Syn.shift k)) (Syn.shift R))
      (pw (rootDenominator (Syn.shift H) (Syn.shift q) (succ (Syn.shift k)) (Syn.shift R)) (Syn.shift k))
      (pw (rootNumerator (succ (var 0)) (Syn.shift H) (Syn.shift p) (Syn.shift q)) (Syn.shift k))
      (stepScale (Syn.shift p) (Syn.shift q) (Syn.shift k)) (Syn.shift L) (unit (Syn.shift s)))
    (GaussianEulerLowerBlockWeight.rowDenominator (rootDenominator (Syn.shift H) (Syn.shift q) (succ (Syn.shift k)) (Syn.shift R))
      (pw (rootNumerator (succ (var 0)) (Syn.shift H) (Syn.shift p) (Syn.shift q)) (Syn.shift k)) (unit (Syn.shift s))))
def source (F : PR 3) (s H p q k R L x : PTm n) : Fm PTm n := le one H ⋏
  (le p q ⋏ (le one (totalWidth H p q (succ k)) ⋏ panelRows F s H p q k R L x))
ipra_subst panelRows [Syn.subst_shift, Syn.shift_subst, stepScale]
ipra_subst source [totalWidth]

theorem panel_rows_at (F : PR 3) (i s H p q k R L x : PTm n) (h : Γ ⊢[PRAAx] panelRows F s H p q k R L x) (hi : Γ ⊢[PRAAx] lt i H) : Γ ⊢[PRAAx]
    summandsBounded (offB (sampleBody F)) (panelWidth i H p q (succ k))
      (pairT (offset i H p q (succ k)) (gridData s H p q k R x))
      (GaussianEulerLowerBlockWeight.rowNumerator (rootDenominator H q (succ k) R) (pw (rootDenominator H q (succ k) R) k)
        (pw (rootNumerator (succ i) H p q) k) (stepScale p q k) L (unit s))
      (GaussianEulerLowerBlockWeight.rowDenominator (rootDenominator H q (succ k) R) (pw (rootNumerator (succ i) H p q) k) (unit s)) := by
  have rule := h.allE i
  simp [panelRows,panelWidth,stepScale] at rule
  exact .impE rule hi

private theorem scaled_source (F : PR 3) (s H p q k R L x : PTm n)
    (h : Γ ⊢[PRAAx] source F s H p q k R L x) :
    Γ ⊢[PRAAx] GaussianScaledLowerRootQuadrature.source F s H p q k R L one x := by
  refine .andI h.andE₁ (.andI h.andE₂.andE₁ (.andI h.andE₂.andE₂.andE₁ (.allI (.impI (.allI (.impI ?_))))))
  have hp : (lt (var 0) (Syn.shift H) :: Γ.map Fm.shift) ⊢[PRAAx]
      panelRows F (Syn.shift s) (Syn.shift H) (Syn.shift p) (Syn.shift q) (Syn.shift k)
        (Syn.shift R) (Syn.shift L) (Syn.shift x) := by
    simpa only [Fm.shift, Syn.shift, subst_panelRows] using h.andE₂.andE₂.andE₂.shift.wk
  have hr := panel_rows_at F (var 0) (Syn.shift s) (Syn.shift H) (Syn.shift p) (Syn.shift q)
    (Syn.shift k) (Syn.shift R) (Syn.shift L) (Syn.shift x) hp Prf.hyp0
  have hb := GaussianUniformFiniteSumBound.summand_bound_at _ _ _ _ _ (var 0)
    (by simpa only [Fm.shift, GaussianUniformFiniteSumBound.subst_summandsBounded] using hr.shift.wk) Prf.hyp0
  simpa only [Syn.shift, one, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero, PTm.subst_mul] using
    bound_congr (.eqRefl _) (one_mul _).eqSymm (.eqRefl _) hb

/-- The original weighted-block conversion is used without changing any
root-grid or panel code. -/
theorem panel_norm (F : PR 3) (i s H p q k R L x : PTm n) (hi : Γ ⊢[PRAAx] lt i H)
    (h : Γ ⊢[PRAAx] source F s H p q k R L x) : Γ ⊢[PRAAx]
    bounded (qmul (weightedPoint H p q k R) (block cutF (sampleBody F) i (cutData H p q (succ k)) (gridData s H p q k R x)))
      (GaussianEulerLowerBlockWeight.numerator (rootDenominator H q (succ k) R) (stepScale p q k) L (unit s))
      (GaussianEulerLowerBlockWeight.denominator (rootDenominator H q (succ k) R) (unit s)) :=
  bound_congr (.eqRefl _) (one_mul _) (.eqRefl _)
    (GaussianScaledLowerRootQuadrature.panel_norm F i s H p q k R L one x hi (scaled_source F s H p q k R L x h))

theorem weighted_panels (F : PR 3) (s H p q k R L x : PTm n) (h : Γ ⊢[PRAAx] source F s H p q k R L x) : Γ ⊢[PRAAx]
    summandsBounded (weightedPanelBody F) H (panelData s H p q k R x)
      (GaussianEulerLowerBlockWeight.numerator (rootDenominator H q (succ k) R) (stepScale p q k) L (unit s))
      (GaussianEulerLowerBlockWeight.denominator (rootDenominator H q (succ k) R) (unit s)) := by
  refine .allI (.impI ?_)
  have hs : Γ.map Fm.shift ⊢[PRAAx] source F (Syn.shift s) (Syn.shift H) (Syn.shift p) (Syn.shift q)
      (Syn.shift k) (Syn.shift R) (Syn.shift L) (Syn.shift x) := by simpa [Fm.shift, Syn.shift] using h.shift
  have norm := panel_norm F (var 0) (Syn.shift s) (Syn.shift H) (Syn.shift p) (Syn.shift q)
    (Syn.shift k) (Syn.shift R) (Syn.shift L) (Syn.shift x) Prf.hyp0 hs.wk
  let Δ := lt (var 0) (Syn.shift H) :: Γ.map Fm.shift
  have eq := weighted_panel_at (Γ := Δ) F (var 0) (Syn.shift s) (Syn.shift H) (Syn.shift p) (Syn.shift q)
    (Syn.shift k) (Syn.shift R) (Syn.shift x)
  simpa [Δ, summandsBounded, stepScale, Syn.shift] using bound_congr eq.eqSymm (.eqRefl _) (.eqRefl _) norm

/-- Literal existing quadrature and unchanged partitioned finite sums. -/
theorem finite_bound (F : PR 3) (s H p q k R L x : PTm n) (h : Γ ⊢[PRAAx] source F s H p q k R L x) : Γ ⊢[PRAAx]
    bounded (originalQuadrature F s H p q k R x)
      (H*GaussianEulerLowerBlockWeight.numerator (rootDenominator H q (succ k) R) (stepScale p q k) L (unit s))
      (GaussianEulerLowerBlockWeight.denominator (rootDenominator H q (succ k) R) (unit s)) :=
  bound_congr (.eqRefl _) (congrMul (.eqRefl H) (one_mul _)) (.eqRefl _)
    (GaussianScaledLowerRootQuadrature.finite_bound F s H p q k R L one x (scaled_source F s H p q k R L x h))

theorem actual_original_lower_root_grid_finite_bound_closed (F : PR 3) : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 8
    (source F (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) ⟶
      bounded (originalQuadrature F (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 7))
        (var 1*GaussianEulerLowerBlockWeight.numerator (rootDenominator (var 1) (var 3) (succ (var 4)) (var 5))
          (stepScale (var 2) (var 3) (var 4)) (var 6) (unit (var 0)))
        (GaussianEulerLowerBlockWeight.denominator (rootDenominator (var 1) (var 3) (succ (var 4)) (var 5)) (unit (var 0)))) :=
  closeUniv 8 (.impI (finite_bound F _ _ _ _ _ _ _ _ Prf.hyp0))

end LeanProofs.IPRA.Analysis.GaussianLowerRootQuadratureBound
