import IPRADerivations.AnalyticNumberTheory.GRH.Completion.ChartRecentringAssembly
import IPRADerivations.Analysis.FiniteOperations.FiniteSums.GaussianUniformFiniteSumBound
import IPRADerivations.Analysis.RationalArithmetic.Distances.MetricTactics

/-!
# A positive finite quadrature as its own germ family: cap and change of centre

Notation of `FinitePolePilotTail` and `WideCapOverlap`: for a weight program `w` and an argument
program `a` of `(node, datum)`, a node count `N` and a degree `d`,

  `F = buffer w a d N y`,   `F(ζ) = Σ_{i<N} w_i(y)·E_{d+1}(ζ·a_i(y))`,   `E_J(t) = Σ_{k<J} t^k/k!`

(`FinitePolePilotTail.buffer_as_nodes`, exact, for arbitrary `w`, `a`). The continuation treats the
window as a quadrature that is compared with a germ; here the quadrature over a FIXED node range is
itself a germ family (the use: the head of the window, `HeadGermStage`). Its germ inputs:

* `buffer_canonical`, `self_rows`: the canonical coefficients, and the coefficient table of the
  quadrature against itself (`FinitePolePilotTransfer.coefficientRows`, error zero);
* `half_cap_point`, `half_cap`: **the cap from the sum of the weights and a bound of the
  arguments**: if `|w_i| ≤ Wn/Wd` and `|a_i| ≤ A` for every `i < N`, then on `|ζ| ≤ R`

      `|F(ζ)| ≤ N·Wn·3^(R·A)/Wd`,

  uniformly in the degree (`GaussianPositiveExponentialMajorant.disk_bound`). No sign condition:
  the weights and the arguments are arbitrary Gaussian rationals;
* `cap_inner`: a cap on `|ζ| ≤ 64` is a cap on `|ζ| ≤ 32`;
* `half_overlap`: **the change of centre** `chartOverlap (buffer w a d' N y') (buffer w a d N y) (K+2)`
  for a quadrature with nonnegative real weights and arguments, from its own cap `B` on `|ζ| ≤ 32`,
  the truncation guard `(d+1)²(B+1)·2^(K+3) ≤ 2^(7(d'+1))` and the recentring
  `WideCapOverlap.chartRecentring` at the precision `K`. It is `WideCapOverlap.stage_overlap` with
  the germ taken to be the quadrature itself; the precision `K` is a free term;
* `half_stage_overlap`: the same on the schedule `demand cap extra` (`d = degree(t, D(t,k,x), x)`,
  `d' = degree(t+1, k, x)`), with the order relations discharged by
  `WideCapOverlap.schedule_orders` and the recentring taken in the form
  `ChartRecentringHead.kernelRecentring` (`|F'(v/8) − H_{d'}(v)| ≤ 2^-(K+3)`).

Signs. The cap needs none. The change of centre does: `stage_overlap` bounds the discarded
coefficients through `WideCapCoefficients.low_caps`, `high_caps`, which use that the weights and the
arguments are nonnegative reals, and the node comparisons behind `kernelRecentring`
(`NodeArgumentsReduction.recentring_of_exp`, `KernelNodesReduction.coefficients_of_nodes`) are
relative errors against a nonnegative weight. A signed quadrature is therefore handled as the
difference of two nonnegative ones (`HeadGermFactor`).

Not proved here (explicit hypotheses): in `half_cap` the node bounds; in `half_overlap` the
positivity, the cap, the order relations, the truncation guard and the recentring; in
`half_stage_overlap` the positivity, the cap, the truncation guard and `kernelRecentring`. In the
tree `kernelRecentring` follows from the per-node kernel comparison
`NodeArgumentsReduction.nodeKernelExp` by `recentring_of_exp`, `coefficients_of_nodes` and
`ChartRecentringCoefficients.kernel_of_coefficients`; that chain is not run here.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeadGermHalf

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono_one)
open GaussianPositiveRealArithmetic (positiveTerms)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalHorner (evaluate qmul)
open GaussianRationalMetric (bounded subst_bounded)
open GaussianRationalReciprocal (bound_congr bounded_product)
open GaussianUniformFiniteSumBound (summandsBounded subst_summandsBounded summand_bound_at uniform_sum_bound)
open ActualScheduleClock (demand degreeProgram halfDegree)
open FinitePolePilotChain (diskCap disk_cap_at)
open FinitePolePilotTail (nodeBody nodeData subst_nodeData buffer_as_nodes node_at)
open FinitePolePilotTransfer (coefficientRows chartOverlap)
open PrimeRemainderLaplaceCauchyDiskCaps (canonicalCoefficients)
open PrimeRemainderLaplaceCoefficientBuffer (buffer buffer_length coefficient_at coefficient_canonical subst_buffer)
open WideCapOverlap (chartRecentring truncationGuard stage_overlap schedule_orders)
open ChartRecentringHead (kernelRecentring recentring_of_kernel)
open ChartRecentringAssembly (degree_order)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### The quadrature as a germ -/

/-- The coefficients of a quadrature polynomial are canonical. -/
theorem buffer_canonical (weight argument : PTm 2) (d N y : PTm n) :
    Γ ⊢[PRAAx] canonicalCoefficients (buffer weight argument d N y) d (succ d) := by
  unfold canonicalCoefficients
  ipra_enter [hi] using [subst_buffer]
  exact coefficient_canonical _ _ _ _ _ _ hi

/-- The coefficient table of a quadrature against itself: the error is zero at every precision. -/
theorem self_rows (weight argument : PTm 2) (N d y p : PTm n) :
    Γ ⊢[PRAAx] coefficientRows weight argument N d y (buffer weight argument d N y) p := by
  unfold coefficientRows
  ipra_enter [hj] using [subst_buffer]
  exact distance_congr (.eqRefl _) (coefficient_at weight argument _ _ _ (var 0) hj).eqSymm (.eqRefl _) (.eqRefl _)
    (MetricTactics.distance_refl (unit_positive _))

/-! ### The cap -/

/-- **One point**: `|F(z)| ≤ N·Wn·3^(R·A)/Wd` for `|z| ≤ R`, from `|w_i| ≤ Wn/Wd` and `|a_i| ≤ A` on
the node range. -/
theorem half_cap_point (weight argument : PTm 2) (N d y z R A Wn Wd : PTm n)
    (hWd : Γ ⊢[PRAAx] le one Wd)
    (rowsW : Γ ⊢[PRAAx] summandsBounded weight N y Wn Wd)
    (rowsA : Γ ⊢[PRAAx] summandsBounded argument N y A one)
    (hz : Γ ⊢[PRAAx] bounded z R one) :
    Γ ⊢[PRAAx] bounded (evaluate (buffer weight argument d N y) z) (N*(Wn*pw (num 3) (R*A))) Wd := by
  refine bound_congr (buffer_as_nodes weight argument d N y z).eqSymm (.eqRefl _) (.eqRefl _)
    (uniform_sum_bound (nodeBody weight argument) N (nodeData (succ d) z y) (Wn*pw (num 3) (R*A)) Wd hWd ?_)
  unfold summandsBounded
  ipra_enter [hi] with [hWd, rowsW, rowsA, hz] using [subst_summandsBounded, subst_bounded, subst_nodeData,
    LeanProofs.IPRA.PTm.subst_num]
  have hwi := summand_bound_at weight _ _ _ _ (var 0) rowsW hi
  have hai := summand_bound_at argument _ _ _ _ (var 0) rowsA hi
  have hE := GaussianPositiveExponentialMajorant.disk_bound _ _ (Syn.shift d)
    (bound_congr (.eqRefl _) (.eqRefl _) (one_mul one) (bounded_product _ _ _ one _ one (le_refl one) (le_refl one) hz hai))
  exact bound_congr (node_at weight argument (var 0) (succ (Syn.shift d)) _ _).eqSymm (.eqRefl _)
    (Common.mul_one_right _) (bounded_product _ _ _ _ _ one hWd (le_refl one) hwi hE)

/-- **The cap of a quadrature polynomial** on `|ζ| ≤ R`, uniform in the degree. -/
theorem half_cap (weight argument : PTm 2) (N d y R A Wn Wd : PTm n)
    (hWd : Γ ⊢[PRAAx] le one Wd)
    (rowsW : Γ ⊢[PRAAx] summandsBounded weight N y Wn Wd)
    (rowsA : Γ ⊢[PRAAx] summandsBounded argument N y A one) :
    Γ ⊢[PRAAx] diskCap (buffer weight argument d N y) R one (N*(Wn*pw (num 3) (R*A))) Wd := by
  unfold diskCap
  ipra_enter [hz] with [hWd, rowsW, rowsA] using [subst_summandsBounded, subst_buffer, LeanProofs.IPRA.PTm.subst_num]
  exact half_cap_point weight argument _ _ _ (var 0) _ _ _ _ hWd rowsW rowsA hz

/-- A cap on `|ζ| ≤ 64` is a cap on `|ζ| ≤ 32`. -/
theorem cap_inner (C A : PTm n) (h : Γ ⊢[PRAAx] diskCap C (num 64) one A one) :
    Γ ⊢[PRAAx] diskCap C (num 32) one A one := by
  unfold diskCap
  ipra_enter [hw] with [h]
  exact disk_cap_at _ _ _ _ _ (var 0) h
    (bounded_radius_mono_one (le_of_eq_add (d := num 32) (by ipra_ring)) hw)

/-! ### The change of centre -/

/-- **The change of centre of a nonnegative quadrature over a fixed node range**, at the free
precision `K`. -/
theorem half_overlap (weight argument : PTm 2) (N d d' I y y' B p K : PTm n)
    (hw : Γ ⊢[PRAAx] positiveTerms weight N y) (ha : Γ ⊢[PRAAx] positiveTerms argument N y)
    (wide : Γ ⊢[PRAAx] diskCap (buffer weight argument d N y) (num 32) one B one)
    (hI : Γ ⊢[PRAAx] le I d) (h8 : Γ ⊢[PRAAx] le (num 8*I) p) (h4 : Γ ⊢[PRAAx] le (num 4*d) p)
    (h5 : Γ ⊢[PRAAx] le (num 5*succ d') (succ I))
    (guard : Γ ⊢[PRAAx] truncationGuard d d' B K)
    (rec : Γ ⊢[PRAAx] chartRecentring weight argument N d d' y y' K) :
    Γ ⊢[PRAAx] chartOverlap (buffer weight argument d' N y') (buffer weight argument d N y) (K+two) :=
  stage_overlap weight argument N N d d' I y y' (buffer weight argument d N y) B p K (le_refl N) hw ha
    (buffer_length weight argument d N y) (buffer_canonical weight argument d N y) wide
    (self_rows weight argument N d y p) hI h8 h4 h5 guard rec

/-- **The change of centre between the stages `t` and `t+1` of the schedule** `demand cap extra`,
for the demand `k` of the stage `t+1`, at the free precision `K`. -/
theorem half_stage_overlap (weight argument : PTm 2) (cap : PTm 2) (extra : PTm 3) (N t k x B K : PTm n)
    (hw : Γ ⊢[PRAAx] positiveTerms weight N (pairT t x))
    (ha : Γ ⊢[PRAAx] positiveTerms argument N (pairT t x))
    (wide : Γ ⊢[PRAAx] diskCap
      (buffer weight argument (inst3 degreeProgram t (ap3 (demand cap extra) t k x) x) N (pairT t x))
      (num 32) one B one)
    (guard : Γ ⊢[PRAAx] truncationGuard (inst3 degreeProgram t (ap3 (demand cap extra) t k x) x)
      (inst3 degreeProgram (succ t) k x) B K)
    (kernel : Γ ⊢[PRAAx] kernelRecentring weight argument N
      (inst3 degreeProgram t (ap3 (demand cap extra) t k x) x) (inst3 degreeProgram (succ t) k x)
      (pairT t x) (pairT (succ t) x) K) :
    Γ ⊢[PRAAx] chartOverlap
      (buffer weight argument (inst3 degreeProgram (succ t) k x) N (pairT (succ t) x))
      (buffer weight argument (inst3 degreeProgram t (ap3 (demand cap extra) t k x) x) N (pairT t x))
      (K+two) := by
  have o := schedule_orders (Γ := Γ) cap extra t k x
  exact half_overlap weight argument N _ _ (halfDegree cap extra t k x) _ _ B _ K hw ha wide
    o.andE₁ o.andE₂.andE₁ o.andE₂.andE₂.andE₁ o.andE₂.andE₂.andE₂ guard
    (recentring_of_kernel _ _ _ _ _ _ _ _ (degree_order cap extra t k x) kernel)

#print axioms self_rows
#print axioms half_cap
#print axioms half_overlap
#print axioms half_stage_overlap

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeadGermHalf
