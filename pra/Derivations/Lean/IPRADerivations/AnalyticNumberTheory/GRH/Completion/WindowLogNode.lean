import IPRADerivations.AnalyticNumberTheory.GRH.Completion.WindowLogFactor
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.WindowLogSlack

/-!
# The comparison of the representative with the named-log argument from clock guards

Notation as in `KernelExpLog`: at the base datum `x` the base grid `g₀` has the node
`N_i = b + o + i` over `b = 2^v`, the kernel clock `q`, the log clock `P = p ∸ v`, the shift
`u/v'` (`u = u₀`, `v' = v₀`), the kernel denominator `w₀`, `c = u w₀`, `W = w₀ · 2v'`, the kernel
`κ(J) = sample(q, N_i, b, J, W)`, `λ_i = logSample g₀ i x` and the named-log argument
`h_i = (u/v') λ_i / 2`. Write `V = U + 1`, `B = 1 + 3^V V`, `B' = 1 + 3^(TV) (TV)`.

Proved here, as object derivations for free terms:

* `node_comparison`: for `N, b, u, v', w₀ ≥ 1`, `|h| ≤ U`, `J + c ≤ T c`, the order guard
  `16V + (s+4) + 1 ≤ d+1`, the log guard `3^V · 7u · 2^(s+4) ≤ 2^P v'` and the kernel guard
  (`3^V · 7u · 2^(s+4) ≤ 2^q v'`, `s+4 ≤ q`, `8(B'+1) ≤ 2^q`, `2(B+1) · 2^(s+2) · 2B' ≤ 2^q`):

    `|κ(J) - κ(J+c) E_(d+1)(h)| ≤ κ(J+c)/2^(s+1)`      (`shiftComparison … (d+1) (s+1)`).

  Proof: with `ρ = u/(2v')` the product law (`WindowLogProduct.product_law`, constants by
  `WindowLogFactor.rate_step`) gives `|κ(J) - κ(J+c) Z| ≤ 2(B+1)/2^q` for the factor `Z` of the
  exponent `-ρ log(b/N)`, and `|Z - E_(d+1)(h)| ≤ 2^-(s+2)` (`WindowLogFactor.factor_close`). The
  product law at the numerators `0` and `J + c` (constants by `rate_zero`, factor `Z'` of the
  exponent `-((J+c)/c) ρ log(b/N)`, `|Z'| ≤ B'` by `low_factor` and `(J+c)/c ≤ T`) together with
  `|κ(0) - 1| ≤ 2/2^q` (`rep_zero`) gives the lower bound `κ(J+c) ≥ 1/(2B')`
  (`WindowLogSlack.lower_of_product`); the kernel guard turns the absolute error into the relative
  one (`WindowLogSlack.relative_of_absolute`), and `KernelExpLog.relative_of_close` replaces `Z`
  by `E_(d+1)(h)`;
* `window_log`: `KernelExpLog.windowLog g₀ M t d s x` from `halfLog g₀ M U x` (`|h_i| ≤ U` at every
  node `i < M`), `nodeGuard g₀ t U T s d x` (positivity of `u, v', w₀`, `J_(t+1) + c ≤ T c`, the
  order guard), `logClockGuard g₀ U s x` and `kernelGuard g₀ U T s x`.

Not proved here: the hypotheses of `window_log` (the four guards are explicit arithmetic
inequalities on the clocks `q`, `P`, the order `d` and the numerator; `halfLog` is the bound of the
named-log arguments, derived from the harmonic ones in `WindowLogPole`).
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.WindowLogNode

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono subst_unit)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded)
open GaussianPositiveExponentialTermBound (actual_positive_fraction)
open GaussianRationalHorner (qmul canonical positive_product)
open GaussianRationalMetric (qsub qnegative bounded distanceBounded)
open GaussianRationalDistanceOrder (distance_radius_mono)
open RationalGaussianEmbedding (axis axis_congr axis_add axis_negative axis_multiply axis_one)
open PrimeRemainderDyadicLaplaceQuadrature (Grid nodeNum nodeDen)
open PrimeRemainderPositiveLaplaceExponentialRepresentative (sample sample_positive)
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)
open KernelNodesTerm (halfPoint)
open KernelNodesIdentity (truncatedExp)
open KernelExpWeights (shiftComparison stepNumerator stepShift stepDenominator)
open KernelExpLog (logSample windowLog relative_of_close exp_axis)
open WindowLogSlack (relative_of_absolute lower_of_product)
open WindowLogProduct (factor product_law rep_zero factor_canonical)
open WindowLogFactor (halfRate rate_step rate_zero factor_close low_factor)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (Q.mk Γ t)

/-! ### One node -/

/-- The comparison of the representative with the named-log argument at one node, from the
displayed guards. -/
theorem node_comparison (q N b J u v w P U T s d : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hb : Γ ⊢[PRAAx] le one b) (hu : Γ ⊢[PRAAx] le one u)
    (hv : Γ ⊢[PRAAx] le one v) (hw : Γ ⊢[PRAAx] le one w)
    (hh : Γ ⊢[PRAAx] bounded (halfPoint (qmul (radiusPoint u v) (GaussianPositiveRationalLogarithm.sample P N b))) U one)
    (hT : Γ ⊢[PRAAx] le (J+u*w) (T*(u*w)))
    (gd : Γ ⊢[PRAAx] le (num 16*(U+one)+succ (succ (succ (succ s)))+one) (succ d))
    (gP : Γ ⊢[PRAAx] le (pw (num 3) (U+one)*(num 7*u)*unit (succ (succ (succ (succ s))))) (unit P*v))
    (gq : Γ ⊢[PRAAx] le (pw (num 3) (U+one)*(num 7*u)*unit (succ (succ (succ (succ s))))) (unit q*v))
    (gm : Γ ⊢[PRAAx] le (succ (succ (succ (succ s)))) q)
    (g8 : Γ ⊢[PRAAx] le (num 8*(one+pw (num 3) (T*(U+one))*(T*(U+one))+one)) (unit q))
    (gK : Γ ⊢[PRAAx] le (two*(one+pw (num 3) (U+one)*(U+one)+one)*
      (unit (succ (succ s))*(two*(one+pw (num 3) (T*(U+one))*(T*(U+one)))))) (unit q)) :
    Γ ⊢[PRAAx] shiftComparison q N b J (u*w) (w*(two*v))
      (halfPoint (qmul (radiusPoint u v) (GaussianPositiveRationalLogarithm.sample P N b))) (succ d) (succ s) := by
  let c := u*w
  let W := w*(two*v)
  let h := halfPoint (qmul (radiusPoint u v) (GaussianPositiveRationalLogarithm.sample P N b))
  let ρ := halfRate u v
  let γ := radiusPoint (J+c) c
  let B := one+pw (num 3) (U+one)*(U+one)
  let B' := one+pw (num 3) (T*(U+one))*(T*(U+one))
  let κJ := sample q N b J W
  let κ₁ := sample q N b (J+c) W
  let κ₀ := sample q N b zero W
  let Z := factor N b (radiusPoint (J+c) W) (qnegative ρ) q
  let Z' := factor N b (radiusPoint (J+c) W) (qnegative (qmul γ ρ)) q
  have hc : Γ ⊢[PRAAx] le one c := positive_product _ _ hu hw
  have hW : Γ ⊢[PRAAx] le one W := positive_product _ _ hw (positive_product _ _ Common.one_le_two hv)
  have hB' : Γ ⊢[PRAAx] le one B' := le_add_right _ _
  have h2B' : Γ ⊢[PRAAx] le one (two*B') := positive_product _ _ Common.one_le_two hB'
  have hq := unit_positive (Γ := Γ) q
  have h4 : Γ ⊢[PRAAx] le one (num 4) := by ipra_le 3
  -- the factor `Z` against `E_(d+1)(h)`, and the product law at `J`
  have fc := factor_close N b u v (J+c) W P q U (succ (succ s)) d hN hb hv hh gP gq gm gd
  have pl := product_law q N b J (J+c) W (qnegative ρ) B hN hb hW (rate_step J u v w hv hw) fc.andE₂.andE₂
  -- the lower bound of `κ(J+c)`
  have hγ : Γ ⊢[PRAAx] bounded γ T one :=
    bounded_radius_mono _ _ _ _ _ hc (le_refl one) (le_congr (Common.mul_one_right' _) (.eqRefl _) hT) (radius_bounded _ _ hc)
  have aγ : Γ ⊢[PRAAx] axis γ := (actual_positive_fraction _ _ hc).andE₁
  have lf := low_factor N b u v (J+c) W γ T P q U (succ (succ s)) hN hb hv hγ aγ hh gP gq
  have pl0 := product_law q N b zero (J+c) W (qnegative (qmul γ ρ)) B' hN hb hW (rate_zero J u v w hu hv hw) lf.andE₁
  have z0 := rep_zero q N b W hN hb hW
  have a₀ : Γ ⊢[PRAAx] axis κ₀ := (sample_positive q N b zero W).andE₁
  have a₁ : Γ ⊢[PRAAx] axis κ₁ := (sample_positive q N b (J+c) W).andE₁
  have aJ : Γ ⊢[PRAAx] axis κJ := (sample_positive q N b J W).andE₁
  have d0 : Γ ⊢[PRAAx] distanceBounded κ₀ (qmul κ₁ Z') one (num 4) :=
    distance_radius_mono _ _ _ _ _ _ hq h4
      (le_congr (show Γ ⊢[PRAAx] num 8*(one+pw (num 3) (T*(U+one))*(T*(U+one))+one) ≐
        two*(one+pw (num 3) (T*(U+one))*(T*(U+one))+one)*num 4 by ipra_ring) (one_mul _).eqSymm g8) pl0
  have d1 : Γ ⊢[PRAAx] distanceBounded κ₀ GaussianRationalSyntheticDivision.qone one (num 4) :=
    distance_radius_mono _ _ _ _ _ _ hq h4
      (le_congr (show Γ ⊢[PRAAx] (num 8 : PTm n) ≐ two*num 4 by ipra_ring) (one_mul _).eqSymm
        (le_trans (show Γ ⊢[PRAAx] le (num 8) (num 8*(one+pw (num 3) (T*(U+one))*(T*(U+one))+one)) by
          ipra_le 8*𝔞 (pw (num 3) (T*(U+one))*(T*(U+one)))+8) g8)) z0
  have low := lower_of_product κ₁ κ₀ Z' B' hB' (sample_positive q N b (J+c) W) lf.andE₂.andE₁ lf.andE₂.andE₂ lf.andE₁
    (axis_add _ _ a₀ (axis_negative _ (axis_multiply _ _ a₁ lf.andE₂.andE₁))) d0
    (axis_add _ _ a₀ (axis_negative _ axis_one)) d1
  -- the relative comparison with `Z`, then with `E_(d+1)(h)`
  have ah : Γ ⊢[PRAAx] axis h :=
    axis_multiply _ _ (actual_positive_fraction one two Common.one_le_two).andE₁
      (axis_multiply _ _ (actual_positive_fraction u v hv).andE₁ (GaussianPositiveRationalLogarithm.sample_axis _ _ _))
  have aE : Γ ⊢[PRAAx] axis (truncatedExp h (succ d)) := exp_axis h _ ah
  have aZ : Γ ⊢[PRAAx] axis Z :=
    axis_congr (GaussianRationalLinearProduct.add_sub_right _ _ (factor_canonical _ _ _ _ _))
      (axis_add _ _ aE fc.andE₂.andE₁)
  have hΘ : Γ ⊢[PRAAx] le one (unit (succ (succ s))*(two*B')) := positive_product _ _ (unit_positive _) h2B'
  have dJ : Γ ⊢[PRAAx] distanceBounded κJ (qmul κ₁ Z) one (unit (succ (succ s))*(two*B')) :=
    distance_radius_mono _ _ _ _ _ _ hq hΘ (le_congr (.eqRefl _) (one_mul _).eqSymm gK) pl
  have rel := relative_of_absolute κJ κ₁ Z (succ (succ s)) (two*B') h2B' low
    (axis_add _ _ aJ (axis_negative _ (axis_multiply _ _ a₁ aZ))) dJ
  exact relative_of_close κJ κ₁ (truncatedExp h (succ d)) Z (succ s) (sample_positive q N b (J+c) W) rel
    fc.andE₂.andE₁ fc.andE₁

/-! ### The window -/

/-- The bound `|h_i| ≤ U` of the named-log arguments at every node `i < M`. -/
def halfLog (g₀ : Grid) (M U x : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift M) ⟶
    bounded (halfPoint (qmul (radiusPoint (scalarAt g₀.shiftNumerator (Syn.shift x)) (scalarAt g₀.shiftDenominator (Syn.shift x)))
      (logSample g₀ (var 0) (Syn.shift x)))) (Syn.shift U) one)

/-- The node guards at the stage `t`: `u, v', w₀ ≥ 1`, `J_(t+1) + c ≤ T c`, and the order guard
`16(U+1) + (s+4) + 1 ≤ d+1`. -/
def nodeGuard (g₀ : Grid) (t U T s d x : PTm n) : Fm PTm n :=
  le one (scalarAt g₀.shiftNumerator x) ⋏ le one (scalarAt g₀.shiftDenominator x) ⋏
  le one (scalarAt g₀.kernelDenominator x) ⋏
  le (stepNumerator g₀ t x+stepShift g₀ x) (T*stepShift g₀ x) ⋏
  le (num 16*(U+one)+succ (succ (succ (succ s)))+one) (succ d)
ipra_subst nodeGuard [subst_scalarAt, KernelExpWeights.subst_stepNumerator, KernelExpWeights.subst_stepShift]

/-- The log clock guard: `3^(U+1) · 7u · 2^(s+4) ≤ 2^P v'`. -/
def logClockGuard (g₀ : Grid) (U s x : PTm n) : Fm PTm n :=
  le (pw (num 3) (U+one)*(num 7*scalarAt g₀.shiftNumerator x)*unit (succ (succ (succ (succ s)))))
    (unit (monus (scalarAt g₀.logClock x) (scalarAt g₀.gridClock x))*scalarAt g₀.shiftDenominator x)
ipra_subst logClockGuard [subst_scalarAt, subst_unit]

/-- The kernel clock guard: `3^V · 7u · 2^(s+4) ≤ 2^q v'`, `s+4 ≤ q`, `8(B'+1) ≤ 2^q` and
`2(B+1) · 2^(s+2) · 2B' ≤ 2^q`, with `V = U+1`, `B = 1 + 3^V V`, `B' = 1 + 3^(TV) (TV)`. -/
def kernelGuard (g₀ : Grid) (U T s x : PTm n) : Fm PTm n :=
  le (pw (num 3) (U+one)*(num 7*scalarAt g₀.shiftNumerator x)*unit (succ (succ (succ (succ s)))))
    (unit (scalarAt g₀.kernelClock x)*scalarAt g₀.shiftDenominator x) ⋏
  le (succ (succ (succ (succ s)))) (scalarAt g₀.kernelClock x) ⋏
  le (num 8*(one+pw (num 3) (T*(U+one))*(T*(U+one))+one)) (unit (scalarAt g₀.kernelClock x)) ⋏
  le (two*(one+pw (num 3) (U+one)*(U+one)+one)*(unit (succ (succ s))*(two*(one+pw (num 3) (T*(U+one))*(T*(U+one))))))
    (unit (scalarAt g₀.kernelClock x))
ipra_subst kernelGuard [subst_scalarAt, subst_unit]

/-- `windowLog` from the bound of the named-log arguments and the three guards. -/
theorem window_log (g₀ : Grid) (M t d s x U T : PTm n)
    (half : Γ ⊢[PRAAx] halfLog g₀ M U x)
    (node : Γ ⊢[PRAAx] nodeGuard g₀ t U T s d x)
    (logG : Γ ⊢[PRAAx] logClockGuard g₀ U s x)
    (kern : Γ ⊢[PRAAx] kernelGuard g₀ U T s x) :
    Γ ⊢[PRAAx] windowLog g₀ M t d s x := by
  have node' : Γ.map Fm.shift ⊢[PRAAx]
      nodeGuard g₀ (Syn.shift t) (Syn.shift U) (Syn.shift T) (Syn.shift s) (Syn.shift d) (Syn.shift x) := by
    simpa only [Fm.shift,subst_nodeGuard,Syn.shift] using node.shift
  have logG' : Γ.map Fm.shift ⊢[PRAAx] logClockGuard g₀ (Syn.shift U) (Syn.shift s) (Syn.shift x) := by
    simpa only [Fm.shift,subst_logClockGuard,Syn.shift] using logG.shift
  have kern' : Γ.map Fm.shift ⊢[PRAAx] kernelGuard g₀ (Syn.shift U) (Syn.shift T) (Syn.shift s) (Syn.shift x) := by
    simpa only [Fm.shift,subst_kernelGuard,Syn.shift] using kern.shift
  unfold windowLog
  refine .allI (.impI ?_)
  have hh := half.allOpen.wk.impE Prf.hyp0
  have hb : (lt (var 0) (Syn.shift M) :: Γ.map Fm.shift) ⊢[PRAAx] le one (nodeDen g₀ (Syn.shift x)) := unit_positive _
  have hN : (lt (var 0) (Syn.shift M) :: Γ.map Fm.shift) ⊢[PRAAx] le one (nodeNum g₀ (var 0) (Syn.shift x)) :=
    le_trans hb (le_add_right _ _)
  have nd := node'.wk (ψ := lt (var 0) (Syn.shift M))
  have kn := kern'.wk (ψ := lt (var 0) (Syn.shift M))
  exact node_comparison _ _ _ _ _ _ _ _ _ _ _ _ hN hb nd.andE₁ nd.andE₂.andE₁ nd.andE₂.andE₂.andE₁ hh
    nd.andE₂.andE₂.andE₂.andE₁ nd.andE₂.andE₂.andE₂.andE₂ (logG'.wk (ψ := lt (var 0) (Syn.shift M))) kn.andE₁
    kn.andE₂.andE₁ kn.andE₂.andE₂.andE₁ kn.andE₂.andE₂.andE₂

#print axioms node_comparison
#print axioms window_log

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.WindowLogNode
