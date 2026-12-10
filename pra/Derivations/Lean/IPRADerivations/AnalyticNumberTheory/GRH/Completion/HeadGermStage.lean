import IPRADerivations.AnalyticNumberTheory.GRH.Completion.HeadGermHalf
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.HeadGermFactor
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PoleSumFactor

/-!
# The headed model program: `(G − Hd)·H` as a germ program of the continuation

## The programs

The germ program of the continuation is a program of `(stage, demand, datum)`; the degree is
`d = degreeProgram`. For weight and argument programs `w`, `a` of `(node, stage datum)` and a node
count `Nh` of the datum,

  `headHalf w a Nh (t,p,x) = buffer w a d(t,p,x) Nh(x) (t,x)`:

the Taylor polynomial of degree `d` of the exponential sum `Σ_{i<Nh(x)} w_i(t,x)·e^{ζ·a_i(t,x)}`
over a node range that does not depend on the stage or on the demand (`head_half_at`). The stage
enters exactly as it enters the window polynomial of the continuation
(`buffer w̃ a d N_t (t,x)`): through the stage datum `(t,x)` at which the weights and the arguments
are read; the chart variable `ζ` is the same.

For a germ program `G` and two such halves,

  `headedFactor G Hp Hm (t,p,x) = headedTable G(t,p,x) Hp(t,p,x) Hm(t,p,x) d`   (`G − Hp + Hm`),

and the model program is `ModelJoinProduct.productProgram (headedFactor G Hp Hm) H`: the truncated
product with a factor family `H`. With `G` the charts of the pole sum (`Ψ`), `Hd = Hp − Hm` the head
of the window and `H` the anchor family (`2^(−ν)·2^(rs)`) this is a germ program of
`2^(−ν)·2^(rs)·(Ψ − Hd)`.

## The inputs at one stage

At the stage `t`, for the demand `k` of the stage `t+1`, `p = D(t,k,x)`, `D = demand cap extra`,
`d = degree(t,p,x)`, `d' = degree(t+1,k,x)`, `E = k + 3 + b`:

* `baseSide G D Ag b t k x`: lengths of `G(t,p,x)`, `G(t+1,k,x)`, caps `Ag` on `|ζ| ≤ 64`, and the
  change of centre of `G` with error `2^-(E+1)` (one bit more than `PoleSumFactor.factorSide`);
* `halfSide w a Nh cap extra A b t k x`: the weights and the arguments are nonnegative reals on the
  node range at `(t,x)`; caps `A` on `|ζ| ≤ 64` of the two polynomials; the truncation guard
  `(d+1)²(A+1)·2^(E+3) ≤ 2^(7(d'+1))`; and `ChartRecentringHead.kernelRecentring` at the precision
  `E`. `half_side_overlap`: it gives the change of centre of the half with error `2^-(E+2)`;
* `PoleSumFactor.factorSide H D Ah b t k x`, `PoleSumFactor.productSide cap D A Ah b t k x`: the
  factor family and the guards of the truncated product, unchanged, with the cap `A` of the headed
  factor in place of the cap of `G`.

* `headed_stage`: with `Ag + (Am + Ap) ≤ A` these give
  `ModelJoinProduct.productStageBody (headedFactor G Hp Hm) H cap D A Ah b t k x`;
  `headed_wide_stage`: hence `WideCapAssembly.wideGermInputs` of the model program;
* `headedPathInputs`, `headed_path`, `headed_wide_on_schedule`: the same at the stages `0 < t < T` of
  the backward schedule, in the form of the hypothesis `germsPos` of the continuation.

Not proved here: every item of `baseSide`, `halfSide`, `factorSide`, `productSide` is a hypothesis
(suppliers: `HeadGermAgreement.polar_base_side` for the charts of the pole sum; `HeadGermHalf.half_cap`
for the caps of a half; `HeadGermKernel.rho_kernel_recentring` for the kernel recentring;
`PoleSumAnchor.factor_side_of_anchor` for the anchor family). Nothing is assumed about what the halves
are sums over.
-/

set_option autoImplicit false
set_option maxHeartbeats 3200000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeadGermStage

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.BackwardDemand (horizon)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianPositiveRealArithmetic (positiveTerms)
open ActualScheduleAssembly (onSchedule)
open ActualScheduleClock (demand degreeProgram)
open FinitePolePilotChain (diskCap)
open FinitePolePilotTransfer (chartOverlap)
open PrimeRemainderLaplaceCoefficientBuffer (buffer buffer_length subst_buffer)
open WideTransformCharts (onDatum on_datum)
open AgreementChainModel (disk_cap_mono)
open WideCapOverlap (truncationGuard)
open ChartRecentringHead (kernelRecentring)
open WideCapAssembly (wideGermInputs)
open ModelJoinProduct (productProgram productStageBody productPathInputs product_wide_stage
  product_wide_on_schedule)
open PoleSumFactor (factorSide productSide)
open HeadGermHalf (cap_inner half_stage_overlap)
open HeadGermFactor (headedTable subst_headedTable headed_length headed_cap headed_overlap overlap_precision)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### The programs -/

/-- **A half of the head as a germ program** of `(stage, demand, datum)`: the Taylor polynomial of the
degree of the continuation of the exponential sum over the nodes `i < Nh(x)`, read at the stage
datum `(t, x)`. -/
def headHalf (weight argument : PTm 2) (Nh : PTm 1) : PTm 3 :=
  buffer weight argument degreeProgram (onDatum Nh) (pairT (var 0) (var 2))

theorem head_half_at (weight argument : PTm 2) (Nh : PTm 1) (t p x : PTm n) :
    inst3 (headHalf weight argument Nh) t p x =
      buffer weight argument (inst3 degreeProgram t p x) (inst1 Nh x) (pairT t x) := by
  have hN := on_datum (n := n) Nh t p x
  simp only [inst3] at hN
  simp only [headHalf, inst3, subst_buffer, subst_pairT, hN, Syn.subst_var, Matrix.cons_val_zero,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]

/-- **The headed factor** `G − Hp + Hm` of the degree of the continuation. -/
def headedFactor (G Hp Hm : PTm 3) : PTm 3 := headedTable G Hp Hm degreeProgram

theorem headed_factor_at (G Hp Hm : PTm 3) (t p x : PTm n) :
    inst3 (headedFactor G Hp Hm) t p x =
      headedTable (inst3 G t p x) (inst3 Hp t p x) (inst3 Hm t p x) (inst3 degreeProgram t p x) := by
  simp only [headedFactor, inst3, subst_headedTable]

/-! ### The inputs at one stage -/

/-- The inputs of the base germ family `G` at the stage `t`: lengths, caps `Ag` on `|ζ| ≤ 64`, and the
change of centre with error `2^(−(k+4+b))`. -/
def baseSide (G : PTm 3) (D : PR 3) (Ag b t k x : PTm n) : Fm PTm n :=
  (length (inst3 G t (ap3 D t k x) x) ≐ succ (inst3 degreeProgram t (ap3 D t k x) x)) ⋏
  (length (inst3 G (succ t) k x) ≐ succ (inst3 degreeProgram (succ t) k x)) ⋏
  diskCap (inst3 G t (ap3 D t k x) x) (num 64) one Ag one ⋏
  diskCap (inst3 G (succ t) k x) (num 64) one Ag one ⋏
  chartOverlap (inst3 G (succ t) k x) (inst3 G t (ap3 D t k x) x) (succ (succ (k+two)+b))

/-- The inputs of one nonnegative half at the stage `t`: positivity on the node range, caps `A` on
`|ζ| ≤ 64`, the truncation guard and the kernel recentring at the precision `k + 3 + b`. -/
def halfSide (weight argument : PTm 2) (Nh : PTm 1) (cap : PTm 2) (extra : PTm 3) (A b t k x : PTm n) :
    Fm PTm n :=
  positiveTerms weight (inst1 Nh x) (pairT t x) ⋏
  positiveTerms argument (inst1 Nh x) (pairT t x) ⋏
  diskCap (buffer weight argument (inst3 degreeProgram t (ap3 (demand cap extra) t k x) x) (inst1 Nh x)
    (pairT t x)) (num 64) one A one ⋏
  diskCap (buffer weight argument (inst3 degreeProgram (succ t) k x) (inst1 Nh x) (pairT (succ t) x))
    (num 64) one A one ⋏
  truncationGuard (inst3 degreeProgram t (ap3 (demand cap extra) t k x) x)
    (inst3 degreeProgram (succ t) k x) A (succ (k+two)+b) ⋏
  kernelRecentring weight argument (inst1 Nh x) (inst3 degreeProgram t (ap3 (demand cap extra) t k x) x)
    (inst3 degreeProgram (succ t) k x) (pairT t x) (pairT (succ t) x) (succ (k+two)+b)

/-- **The change of centre of one half** with error `2^(−(k+5+b))`. -/
theorem half_side_overlap (weight argument : PTm 2) (Nh : PTm 1) (cap : PTm 2) (extra : PTm 3)
    (A b t k x : PTm n) (h : Γ ⊢[PRAAx] halfSide weight argument Nh cap extra A b t k x) :
    Γ ⊢[PRAAx] chartOverlap
      (buffer weight argument (inst3 degreeProgram (succ t) k x) (inst1 Nh x) (pairT (succ t) x))
      (buffer weight argument (inst3 degreeProgram t (ap3 (demand cap extra) t k x) x) (inst1 Nh x)
        (pairT t x))
      (succ (succ (succ (k+two)+b))) :=
  overlap_precision _ _ (succ (k+two)+b+two) _ (by ipra_ring)
    (half_stage_overlap weight argument cap extra (inst1 Nh x) t k x A (succ (k+two)+b) h.andE₁
      h.andE₂.andE₁ (cap_inner _ _ h.andE₂.andE₂.andE₁) h.andE₂.andE₂.andE₂.andE₂.andE₁
      h.andE₂.andE₂.andE₂.andE₂.andE₂)

/-- **The stage inputs of the truncated product `(G − Hp + Hm)·H`** from those of `G`, of the two
halves and of the factor family. -/
theorem headed_stage (G : PTm 3) (wp ap wm am : PTm 2) (Nh : PTm 1) (H : PTm 3) (cap : PTm 2)
    (extra : PTm 3) (Ag Ap Am A Ah b t k x : PTm n)
    (hA : Γ ⊢[PRAAx] le (Ag+(Am+Ap)) A)
    (base : Γ ⊢[PRAAx] baseSide G (demand cap extra) Ag b t k x)
    (pos : Γ ⊢[PRAAx] halfSide wp ap Nh cap extra Ap b t k x)
    (neg : Γ ⊢[PRAAx] halfSide wm am Nh cap extra Am b t k x)
    (fac : Γ ⊢[PRAAx] factorSide H (demand cap extra) Ah b t k x)
    (prd : Γ ⊢[PRAAx] productSide cap (demand cap extra) A Ah b t k x) :
    Γ ⊢[PRAAx] productStageBody (headedFactor G (headHalf wp ap Nh) (headHalf wm am Nh)) H cap
      (demand cap extra) A Ah b t k x := by
  have lP := buffer_length (Γ := Γ) wp ap (inst3 degreeProgram t (ap3 (demand cap extra) t k x) x)
    (inst1 Nh x) (pairT t x)
  have lM := buffer_length (Γ := Γ) wm am (inst3 degreeProgram t (ap3 (demand cap extra) t k x) x)
    (inst1 Nh x) (pairT t x)
  have lP' := buffer_length (Γ := Γ) wp ap (inst3 degreeProgram (succ t) k x) (inst1 Nh x)
    (pairT (succ t) x)
  have lM' := buffer_length (Γ := Γ) wm am (inst3 degreeProgram (succ t) k x) (inst1 Nh x)
    (pairT (succ t) x)
  have h1 : Γ ⊢[PRAAx] le one (one : PTm n) := le_refl one
  have hle : Γ ⊢[PRAAx] le ((Ag+(Am+Ap))*one) (A*one) := mul_le_mul_right one hA
  have wF := disk_cap_mono _ _ _ _ one A one h1 h1 hle
    (headed_cap _ _ _ _ (num 64) one Ag Ap Am one base.andE₁ lP lM h1 base.andE₂.andE₂.andE₁
      pos.andE₂.andE₂.andE₁ neg.andE₂.andE₂.andE₁)
  have wF' := disk_cap_mono _ _ _ _ one A one h1 h1 hle
    (headed_cap _ _ _ _ (num 64) one Ag Ap Am one base.andE₂.andE₁ lP' lM' h1 base.andE₂.andE₂.andE₂.andE₁
      pos.andE₂.andE₂.andE₂.andE₁ neg.andE₂.andE₂.andE₂.andE₁)
  have ovF := headed_overlap _ _ _ _ _ _ _ _ (succ (k+two)+b) base.andE₂.andE₁ lP' lM' base.andE₁ lP lM
    base.andE₂.andE₂.andE₂.andE₂ (half_side_overlap wp ap Nh cap extra Ap b t k x pos)
    (half_side_overlap wm am Nh cap extra Am b t k x neg)
  unfold productStageBody
  simp only [headed_factor_at, head_half_at]
  exact .andI (.andI (headed_length _ _ _ _) (.andI fac.andE₁ (.andI (headed_length _ _ _ _) fac.andE₂.andE₁)))
    (.andI (.andI wF (.andI fac.andE₂.andE₂.andE₁ (.andI wF' fac.andE₂.andE₂.andE₂.andE₁)))
      (.andI (.andI prd.andE₁ (.andI ovF fac.andE₂.andE₂.andE₂.andE₂)) prd.andE₂))

/-- **The wide germ inputs of the model program at one stage.** -/
theorem headed_wide_stage (G : PTm 3) (wp ap wm am : PTm 2) (Nh : PTm 1) (H : PTm 3) (cap : PTm 2)
    (extra : PTm 3) (Ag Ap Am A Ah b t k x : PTm n)
    (hA : Γ ⊢[PRAAx] le (Ag+(Am+Ap)) A)
    (base : Γ ⊢[PRAAx] baseSide G (demand cap extra) Ag b t k x)
    (pos : Γ ⊢[PRAAx] halfSide wp ap Nh cap extra Ap b t k x)
    (neg : Γ ⊢[PRAAx] halfSide wm am Nh cap extra Am b t k x)
    (fac : Γ ⊢[PRAAx] factorSide H (demand cap extra) Ah b t k x)
    (prd : Γ ⊢[PRAAx] productSide cap (demand cap extra) A Ah b t k x) :
    Γ ⊢[PRAAx] wideGermInputs (productProgram (headedFactor G (headHalf wp ap Nh) (headHalf wm am Nh)) H)
      cap (demand cap extra) t k x :=
  product_wide_stage _ H cap (demand cap extra) A Ah b t k x
    (headed_stage G wp ap wm am Nh H cap extra Ag Ap Am A Ah b t k x hA base pos neg fac prd)

/-! ### The positive stages of the schedule -/

/-- The inputs of the headed model at every stage `0 < t < T` of the backward schedule. -/
def headedPathInputs (G : PTm 3) (wp ap wm am : PTm 2) (Nh : PTm 1) (H : PTm 3) (cap : PTm 2)
    (extra : PTm 3) (Ag Ap Am A Ah b T P x : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift T) ⟶ lt zero (var 0) ⟶
    (baseSide G (demand cap extra) (Syn.shift Ag) (Syn.shift b) (var 0)
        (horizon (demand cap extra) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x) ⋏
      halfSide wp ap Nh cap extra (Syn.shift Ap) (Syn.shift b) (var 0)
        (horizon (demand cap extra) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x) ⋏
      halfSide wm am Nh cap extra (Syn.shift Am) (Syn.shift b) (var 0)
        (horizon (demand cap extra) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x) ⋏
      factorSide H (demand cap extra) (Syn.shift Ah) (Syn.shift b) (var 0)
        (horizon (demand cap extra) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x) ⋏
      productSide cap (demand cap extra) (Syn.shift A) (Syn.shift Ah) (Syn.shift b) (var 0)
        (horizon (demand cap extra) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x)))

/-- **The inputs of the truncated product on the schedule.** -/
theorem headed_path (G : PTm 3) (wp ap wm am : PTm 2) (Nh : PTm 1) (H : PTm 3) (cap : PTm 2)
    (extra : PTm 3) (Ag Ap Am A Ah b T P x : PTm n)
    (hA : Γ ⊢[PRAAx] le (Ag+(Am+Ap)) A)
    (path : Γ ⊢[PRAAx] headedPathInputs G wp ap wm am Nh H cap extra Ag Ap Am A Ah b T P x) :
    Γ ⊢[PRAAx] productPathInputs (headedFactor G (headHalf wp ap Nh) (headHalf wm am Nh)) H cap
      (demand cap extra) A Ah b T P x := by
  unfold productPathInputs
  ipra_enter [hlt, hpos] with [hA]
  have h := (path.allOpen.wk.wk.impE hlt).impE hpos
  exact headed_stage G wp ap wm am Nh H cap extra (Syn.shift Ag) (Syn.shift Ap) (Syn.shift Am) (Syn.shift A)
    (Syn.shift Ah) (Syn.shift b) (var 0) _ (Syn.shift x) hA h.andE₁ h.andE₂.andE₁ h.andE₂.andE₂.andE₁
    h.andE₂.andE₂.andE₂.andE₁ h.andE₂.andE₂.andE₂.andE₂

/-- **The wide germ inputs of the headed model program at the positive stages of the schedule**
(the hypothesis `germsPos` of `AgreementEndpointNode.germ_join_agreement`). -/
theorem headed_wide_on_schedule (G : PTm 3) (wp ap wm am : PTm 2) (Nh : PTm 1) (H : PTm 3) (cap : PTm 2)
    (extra : PTm 3) (Ag Ap Am A Ah b T P x : PTm n)
    (hA : Γ ⊢[PRAAx] le (Ag+(Am+Ap)) A)
    (path : Γ ⊢[PRAAx] headedPathInputs G wp ap wm am Nh H cap extra Ag Ap Am A Ah b T P x) :
    Γ ⊢[PRAAx] onSchedule T (lt zero (var 0) ⟶
      wideGermInputs (productProgram (headedFactor G (headHalf wp ap Nh) (headHalf wm am Nh)) H) cap
        (demand cap extra) (var 0)
        (horizon (demand cap extra) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x)) :=
  product_wide_on_schedule _ H cap (demand cap extra) A Ah b T P x
    (headed_path G wp ap wm am Nh H cap extra Ag Ap Am A Ah b T P x hA path)

#print axioms half_side_overlap
#print axioms headed_stage
#print axioms headed_wide_on_schedule

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeadGermStage
