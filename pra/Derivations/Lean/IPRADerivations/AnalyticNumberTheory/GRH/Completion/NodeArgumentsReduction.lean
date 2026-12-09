import IPRADerivations.AnalyticNumberTheory.GRH.Completion.NodeArgumentsHarmonic
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.NodeArgumentsSlack
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.KernelNodesReduction
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SlackScheduleTail
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.ActualScheduleAssembly

/-!
# The node row from a kernel comparison with one long truncation

Notation as in `KernelNodesReduction`: nodes `i < M`, weights `w_i = weight(i,y)`,
`w'_i = weight(i,y')`, arguments `a_i = argument(i,y)`, `E_K(q) = ∑_{l<K} q^l/l!`
(`KernelNodesIdentity.truncatedExp`), `K_j = (d+1) ∸ j`.

The per-node kernel comparison is stated with ONE truncation order, the long order `d+1`, at the
precision `s+1`:

  `nodeKernelExp weight argument M K y y' s`:  for every node `i < M`,
      `|w'_i - w_i E_K(a_i/2)| ≤ w_i / 2^s`   (two-sided, real axis),

used at `K = d+1` and the precision `s+1`. The truncation order is no longer tied to the degree
`j` of the node row. Proved here, as object derivations for free terms:

* `tail_positive`: the finite Taylor tail `∑_{K≤l<K+k} q^l/l!` of a nonnegative real `q` is a
  nonnegative real;
* `row_of_exp`: one node, one degree `j ≤ d'`: from `nodeKernelExp … (d+1) … (s+1)`, `w_i ≥ 0`,
  `a_i ≥ 0`, `|a_i/2| ≤ R`, `1 ≤ R` and the degree gap `16R + s + 1 + d' ≤ d + 1`, the node row
  `|w'_i - w_i E_(K_j)(a_i/2)| ≤ w_i/2^s`. The truncation difference
  `E_(d+1) - E_(K_j) = ∑_{K_j ≤ l < d+1} (a_i/2)^l/l!` is nonnegative and at most
  `2 · 2^-K_j ≤ 2^-(s+1)` (`SlackScheduleTail.taylor_tail`, `K_j ≥ 16R + s + 1 ≥ s + 2`), and
  `NodeArgumentsSlack.relative_of_longer` combines the two halves of the precision;
* `recentring_of_exp`: `KernelNodesReduction.nodeKernelRecentring … s` from these hypotheses;
* `stage_recentring`: on the slack schedule (`SlackScheduleProgram.taylorSlack`) of the stage family
  `stageGrid g₀`, at the stage `t` and the demand `k` of the stage `t+1`, the statement
  `nodeKernelRecentring` required by `SlackScheduleStage.taylor_stage_node_pole_contradiction`
  from `nodeKernelExp` at the order `d+1` and the precision `s+1` (`s` the node precision
  `SlackScheduleProgram.nodePrecision`), the density inputs of the stage `t` (positivity of the
  weights and arguments on the window, through `window_guard` and `positive_grid`), the grid guards
  of the stage `t` (only `1 ≤ u` is used), and the offset guard `offsetRoom g₀ x`. The bound
  `|a_i/2| ≤ R` is `NodeArgumentsHarmonic.stage_half_bounded`, the degree gap is
  `SlackScheduleProgram.degree_gap`, and `1 ≤ R` holds because `τ ≥ 3068`.

Not proved here (hypotheses of `stage_recentring`): `nodeKernelExp` (the kernel comparison with
the long truncation), `densityInputs` and `gridGuards` at the stage `t` (hypotheses of the pole
contradiction already), and the offset guard `offsetRoom g₀ x`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.NodeArgumentsReduction

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono)
open GaussianDominantPairAlgebra (radiusPoint)
open GaussianPositiveExponentialTermBound (actual_positive_fraction)
open GaussianPositiveRealArithmetic (positive positiveTerms positive_term positive_congr positive_multiply
  positive_power positive_inverse_factorial positive_sum subst_positive subst_positiveTerms)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalMetric (bounded distanceBounded qsub subst_bounded)
open GaussianRationalSyntheticDivision (qsub_congr)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalExponentialTail (tail body_at prefix_difference)
open PrimeRemainderDyadicLaplaceQuadrature (Grid nodeDen sourceReady nearRows weightBody argumentBody positive_grid)
open SignedGammaWindowSelection.Grid (scalarAt)
open KernelNodesTerm (halfPoint subst_halfPoint)
open KernelNodesIdentity (truncatedExp subst_truncatedExp)
open KernelNodesWeighted (relative subst_relative)
open KernelNodesReduction (nodeRow nodeKernelRecentring)
open NodeArgumentsSlack (relative_of_longer)
open NodeArgumentsHarmonic (halfBounded subst_halfBounded offsetRoom stage_half_bounded)
open ActualScheduleClock (demand degreeProgram)
open ActualScheduleWindow (windowProgram window_guard gridGuards)
open ActualScheduleFamily (stageGrid)
open ActualScheduleAssembly (densityInputs)
open ChartRecentringGuard (tail_closed)
open SlackScheduleProgram (taylorSlack taylorRadius shiftCeil nodePrecision degree_gap le_monus_of_add_le)
open SlackScheduleTail (taylor_tail)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (Q.mk Γ t)

/-! ### The named statement -/

/-- The per-node kernel comparison with the truncation order `K` (named statement): for every
node `i < M`, `|w_i(y') - w_i(y) E_K(a_i(y)/2)| ≤ w_i(y)/2^s`. -/
def nodeKernelExp (weight argument : PTm 2) (M K y y' s : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift M) ⟶
    relative (inst2 weight (var 0) (Syn.shift y'))
      (qmul (inst2 weight (var 0) (Syn.shift y))
        (truncatedExp (halfPoint (inst2 argument (var 0) (Syn.shift y))) (Syn.shift K)))
      (inst2 weight (var 0) (Syn.shift y)) (radiusPoint one (unit (Syn.shift s))))
ipra_subst nodeKernelExp [Syn.shift_subst,Syn.subst_shift]

theorem exp_at (weight argument : PTm 2) (M K y y' s i : PTm n)
    (h : Γ ⊢[PRAAx] nodeKernelExp weight argument M K y y' s) (hi : Γ ⊢[PRAAx] lt i M) :
    Γ ⊢[PRAAx] relative (inst2 weight i y')
      (qmul (inst2 weight i y) (truncatedExp (halfPoint (inst2 argument i y)) K))
      (inst2 weight i y) (radiusPoint one (unit s)) := by
  ipra_elim h at i with [hi] using [nodeKernelExp]

theorem half_at (argument : PTm 2) (M y R i : PTm n) (h : Γ ⊢[PRAAx] halfBounded argument M y R)
    (hi : Γ ⊢[PRAAx] lt i M) : Γ ⊢[PRAAx] bounded (halfPoint (inst2 argument i y)) R one := by
  ipra_elim h at i with [hi] using [halfBounded]

/-! ### The Taylor tail of a nonnegative real -/

theorem tail_positive (q N k : PTm n) (hq : Γ ⊢[PRAAx] positive q) : Γ ⊢[PRAAx] positive (tail q N k) := by
  apply positive_sum
  have hq' : Γ.map Fm.shift ⊢[PRAAx] positive (Syn.shift q) := by
    simpa only [Fm.shift,subst_positive,Syn.shift] using hq.shift
  have e : Syn.shift (GaussianRationalExponentialTail.data q N) =
      GaussianRationalExponentialTail.data (Syn.shift q) (Syn.shift N) := by
    simp [Syn.shift,GaussianRationalExponentialTail.data]
  refine .allI (.impI ?_)
  rw [e]
  exact positive_congr (body_at (Syn.shift q) (Syn.shift N) (var 0)).eqSymm
    (positive_multiply _ _ (positive_inverse_factorial _) (positive_power _ _ hq'.wk))

/-! ### One node, one degree -/

theorem row_of_exp (weight argument : PTm 2) (M d d' y y' s R i j : PTm n)
    (hw : Γ ⊢[PRAAx] positiveTerms weight M y) (ha : Γ ⊢[PRAAx] positiveTerms argument M y)
    (hR : Γ ⊢[PRAAx] halfBounded argument M y R) (hR1 : Γ ⊢[PRAAx] le one R)
    (gap : Γ ⊢[PRAAx] le (num 16*R+s+one+d') (succ d))
    (exp : Γ ⊢[PRAAx] nodeKernelExp weight argument M (succ d) y y' (succ s))
    (hi : Γ ⊢[PRAAx] lt i M) (hj : Γ ⊢[PRAAx] lt j (succ d')) :
    Γ ⊢[PRAAx] relative (inst2 weight i y')
      (qmul (inst2 weight i y) (truncatedExp (halfPoint (inst2 argument i y)) (monus (succ d) j)))
      (inst2 weight i y) (radiusPoint one (unit s)) := by
  let q := halfPoint (inst2 argument i y)
  let K := monus (succ d) j
  have hwi : Γ ⊢[PRAAx] positive (inst2 weight i y) := positive_term weight M y i hw hi
  have hai : Γ ⊢[PRAAx] positive (inst2 argument i y) := positive_term argument M y i ha hi
  have hq : Γ ⊢[PRAAx] positive q := positive_multiply _ _ (actual_positive_fraction one two Common.one_le_two) hai
  have hqb : Γ ⊢[PRAAx] bounded q R one := half_at argument M y R i hR hi
  have hjd : Γ ⊢[PRAAx] le j d' := Common.le_of_lt_succ hj
  have hK : Γ ⊢[PRAAx] le (num 16*R+s+one) K := le_monus_of_add_le (le_trans (add_le_add_left _ hjd) gap)
  have hjK : Γ ⊢[PRAAx] le j (succ d) := le_trans hjd (le_trans (le_add_left d' (num 16*R+s+one)) gap)
  have split : Γ ⊢[PRAAx] K+j ≐ succ d :=
    (by ipra_ring : Γ ⊢[PRAAx] K+j ≐ j+K).eqTrans (eq_add_of_le hjK).eqSymm
  have t2 : Γ ⊢[PRAAx] distanceBounded (truncatedExp q (K+j)) (truncatedExp q K) two (pw two K) :=
    taylor_tail q R K j hqb (le_trans (by ipra_le 𝔞 s+1) hK)
  have r : Γ ⊢[PRAAx] le (pw two (succ (succ s))) (pw two K) :=
    pw_le_pw_exp Common.one_le_two (le_trans (by ipra_le 16*sl hR1+15) hK)
  have radius : Γ ⊢[PRAAx] le (two*unit (succ s)) (one*pw two K) :=
    le_congr ((pw_succ two (succ s)).eqTrans (mul_comm _ _)) (one_mul _).eqSymm r
  have t1 : Γ ⊢[PRAAx] distanceBounded (truncatedExp q (K+j)) (truncatedExp q K) one (unit (succ s)) :=
    bounded_radius_mono _ _ _ _ _ (pw_one_le Common.one_le_two K) (unit_positive _) radius t2
  have eK : Γ ⊢[PRAAx] truncatedExp q (K+j) ≐ truncatedExp q (succ d) := by
    ipra_congr (truncatedExp (var 0) (var 1) : PTm 2) with [Prf.eqRefl q, split]
  have hb : Γ ⊢[PRAAx] bounded (qsub (truncatedExp q (succ d)) (truncatedExp q K)) one (unit (succ s)) :=
    bound_congr (qsub_congr eK (.eqRefl _)) (.eqRefl _) (.eqRefl _) t1
  have hT : Γ ⊢[PRAAx] positive (qsub (truncatedExp q (succ d)) (truncatedExp q K)) :=
    positive_congr ((prefix_difference q K j).eqSymm.eqTrans (qsub_congr eK (.eqRefl _))) (tail_positive q K j hq)
  exact relative_of_longer _ _ _ _ s hwi (exp_at weight argument M (succ d) y y' (succ s) i exp hi) hT hb

/-- The node row of degree `j ≤ d'` from the comparison with the long truncation. -/
theorem node_row_of_exp (weight argument : PTm 2) (M d d' y y' s R j : PTm n)
    (hw : Γ ⊢[PRAAx] positiveTerms weight M y) (ha : Γ ⊢[PRAAx] positiveTerms argument M y)
    (hR : Γ ⊢[PRAAx] halfBounded argument M y R) (hR1 : Γ ⊢[PRAAx] le one R)
    (gap : Γ ⊢[PRAAx] le (num 16*R+s+one+d') (succ d))
    (exp : Γ ⊢[PRAAx] nodeKernelExp weight argument M (succ d) y y' (succ s))
    (hj : Γ ⊢[PRAAx] lt j (succ d')) :
    Γ ⊢[PRAAx] nodeRow weight argument M d y y' s j := by
  have hw' : Γ.map Fm.shift ⊢[PRAAx] positiveTerms weight (Syn.shift M) (Syn.shift y) := by
    simpa only [Fm.shift,subst_positiveTerms,Syn.shift] using hw.shift
  have ha' : Γ.map Fm.shift ⊢[PRAAx] positiveTerms argument (Syn.shift M) (Syn.shift y) := by
    simpa only [Fm.shift,subst_positiveTerms,Syn.shift] using ha.shift
  have hR' : Γ.map Fm.shift ⊢[PRAAx] halfBounded argument (Syn.shift M) (Syn.shift y) (Syn.shift R) := by
    simpa only [Fm.shift,subst_halfBounded,Syn.shift] using hR.shift
  have exp' : Γ.map Fm.shift ⊢[PRAAx] nodeKernelExp weight argument (Syn.shift M) (succ (Syn.shift d))
      (Syn.shift y) (Syn.shift y') (succ (Syn.shift s)) := by
    simpa only [Fm.shift,subst_nodeKernelExp,Syn.shift,ConciseIPRA.PTm.subst_succ] using exp.shift
  have hR1' : Γ.map Fm.shift ⊢[PRAAx] le one (Syn.shift R) := by
    simpa [Fm.shift,Syn.shift,one] using hR1.shift
  have gap' : Γ.map Fm.shift ⊢[PRAAx] le (num 16*Syn.shift R+Syn.shift s+one+Syn.shift d') (succ (Syn.shift d)) := by
    simpa [Fm.shift,Syn.shift,one] using gap.shift
  have hj' : Γ.map Fm.shift ⊢[PRAAx] lt (Syn.shift j) (succ (Syn.shift d')) := by
    simpa [Fm.shift,Syn.shift,one] using hj.shift
  refine .allI (.impI ?_)
  exact row_of_exp weight argument (Syn.shift M) (Syn.shift d) (Syn.shift d') (Syn.shift y) (Syn.shift y')
    (Syn.shift s) (Syn.shift R) (var 0) (Syn.shift j) hw'.wk ha'.wk hR'.wk hR1'.wk gap'.wk exp'.wk Prf.hyp0 hj'.wk

/-- `nodeKernelRecentring … s` from the comparison with the long truncation `E_(d+1)` at the
precision `s+1`, positivity at `y`, `|a_i/2| ≤ R`, `1 ≤ R` and the degree gap. -/
theorem recentring_of_exp (weight argument : PTm 2) (M d d' y y' s R : PTm n)
    (hw : Γ ⊢[PRAAx] positiveTerms weight M y) (ha : Γ ⊢[PRAAx] positiveTerms argument M y)
    (hR : Γ ⊢[PRAAx] halfBounded argument M y R) (hR1 : Γ ⊢[PRAAx] le one R)
    (gap : Γ ⊢[PRAAx] le (num 16*R+s+one+d') (succ d))
    (exp : Γ ⊢[PRAAx] nodeKernelExp weight argument M (succ d) y y' (succ s)) :
    Γ ⊢[PRAAx] nodeKernelRecentring weight argument M d d' y y' s := by
  have hw' : Γ.map Fm.shift ⊢[PRAAx] positiveTerms weight (Syn.shift M) (Syn.shift y) := by
    simpa only [Fm.shift,subst_positiveTerms,Syn.shift] using hw.shift
  have ha' : Γ.map Fm.shift ⊢[PRAAx] positiveTerms argument (Syn.shift M) (Syn.shift y) := by
    simpa only [Fm.shift,subst_positiveTerms,Syn.shift] using ha.shift
  have hR' : Γ.map Fm.shift ⊢[PRAAx] halfBounded argument (Syn.shift M) (Syn.shift y) (Syn.shift R) := by
    simpa only [Fm.shift,subst_halfBounded,Syn.shift] using hR.shift
  have exp' : Γ.map Fm.shift ⊢[PRAAx] nodeKernelExp weight argument (Syn.shift M) (succ (Syn.shift d))
      (Syn.shift y) (Syn.shift y') (succ (Syn.shift s)) := by
    simpa only [Fm.shift,subst_nodeKernelExp,Syn.shift,ConciseIPRA.PTm.subst_succ] using exp.shift
  have hR1' : Γ.map Fm.shift ⊢[PRAAx] le one (Syn.shift R) := by
    simpa [Fm.shift,Syn.shift,one] using hR1.shift
  have gap' : Γ.map Fm.shift ⊢[PRAAx] le (num 16*Syn.shift R+Syn.shift s+one+Syn.shift d') (succ (Syn.shift d)) := by
    simpa [Fm.shift,Syn.shift,one] using gap.shift
  refine .allI (.impI ?_)
  exact node_row_of_exp weight argument (Syn.shift M) (Syn.shift d) (Syn.shift d') (Syn.shift y) (Syn.shift y')
    (Syn.shift s) (Syn.shift R) (var 0) hw'.wk ha'.wk hR'.wk hR1'.wk gap'.wk exp'.wk Prf.hyp0

/-! ### On the slack schedule of the stage family -/

theorem near_rows_mono (g : Grid) (M N x : PTm n) (h : Γ ⊢[PRAAx] le M N) (hn : Γ ⊢[PRAAx] nearRows g N x) :
    Γ ⊢[PRAAx] nearRows g M x := by
  have h' : Γ.map Fm.shift ⊢[PRAAx] le (Syn.shift M) (Syn.shift N) := by
    simpa [Fm.shift,Syn.shift,one] using h.shift
  refine .allI (.impI ?_)
  exact hn.allOpen.wk.impE (lt_of_lt_of_le Prf.hyp0 h'.wk)

/-- `1 ≤ R`: the tail exponent `τ` is at least `3068`. -/
theorem radius_positive (cap : PTm 2) (g : Grid) (t k x : PTm n) :
    Γ ⊢[PRAAx] le one (taylorRadius cap g t k x) := by
  have c := tail_closed (Γ := Γ) (inst2 cap t x) k
  have h0 : Γ ⊢[PRAAx] le one (num 3068 : PTm n) := by ipra_le 3067
  have h : Γ ⊢[PRAAx] le one (ActualScheduleClock.tail cap t k x) := le_congr (.eqRefl _) c.eqSymm (le_trans h0 (le_add_left _ _))
  have h2 : Γ ⊢[PRAAx] le (ActualScheduleClock.tail cap t k x) (num 32*ActualScheduleClock.tail cap t k x+k+two*shiftCeil g x) := by
    ipra_le 31*𝔞 (ActualScheduleClock.tail cap t k x)+𝔞 k+2*𝔞 (shiftCeil g x)
  exact le_trans h h2

/-- On the slack schedule of the stage family: the per-node kernel recentring of the stage `t`
from the comparison with the long truncation `E_(d+1)` at the precision `s+1`. -/
theorem stage_recentring (g₀ : Grid) (cap : PTm 2) (ℓ : PTm 1) (t k x A : PTm n)
    (density : Γ ⊢[PRAAx] densityInputs (stageGrid g₀) (windowProgram (stageGrid g₀) cap)
      (demand cap (taylorSlack cap (stageGrid g₀) ℓ)) t k x)
    (guards : Γ ⊢[PRAAx] gridGuards (stageGrid g₀) A t x)
    (offset : Γ ⊢[PRAAx] offsetRoom g₀ x)
    (exp : Γ ⊢[PRAAx] nodeKernelExp (weightBody (stageGrid g₀)) (argumentBody (stageGrid g₀))
      (inst3 (windowProgram (stageGrid g₀) cap) (succ t) k x)
      (succ (inst3 degreeProgram t (ap3 (demand cap (taylorSlack cap (stageGrid g₀) ℓ)) t k x) x))
      (pairT t x) (pairT (succ t) x)
      (succ (nodePrecision ℓ k (inst3 degreeProgram (succ t) k x) x))) :
    Γ ⊢[PRAAx] nodeKernelRecentring (weightBody (stageGrid g₀)) (argumentBody (stageGrid g₀))
      (inst3 (windowProgram (stageGrid g₀) cap) (succ t) k x)
      (inst3 degreeProgram t (ap3 (demand cap (taylorSlack cap (stageGrid g₀) ℓ)) t k x) x)
      (inst3 degreeProgram (succ t) k x)
      (pairT t x) (pairT (succ t) x)
      (nodePrecision ℓ k (inst3 degreeProgram (succ t) k x) x) := by
  let g := stageGrid g₀
  let extra := taylorSlack cap g ℓ
  let M := inst3 (windowProgram g cap) (succ t) k x
  let N := inst3 (windowProgram g cap) t (ap3 (demand cap extra) t k x) x
  have hs : Γ ⊢[PRAAx] sourceReady g (pairT t x) := density.andE₁
  have hn : Γ ⊢[PRAAx] nearRows g N (pairT t x) := density.andE₂
  have hn' : Γ ⊢[PRAAx] nearRows g M (pairT t x) := near_rows_mono g M N (pairT t x) (window_guard g cap extra t k x) hn
  have pos := positive_grid g M (pairT t x) hs hn'
  exact recentring_of_exp _ _ _ _ _ _ _ _ (taylorRadius cap g t k x) pos.andE₁ pos.andE₂
    (stage_half_bounded g₀ cap t k x hs guards.andE₂.andE₁ offset) (radius_positive cap g t k x)
    (degree_gap cap g ℓ t k x) exp

#print axioms recentring_of_exp
#print axioms stage_recentring

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.NodeArgumentsReduction
