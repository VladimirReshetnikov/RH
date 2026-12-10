import IPRADerivations.AnalyticNumberTheory.GRH.Completion.FarRightValue
import IPRADerivations.Analysis.Polynomials.Coefficients.NamedCoefficients.GaussianCoefficientNameBounds

/-!
# The starting overlap at one point: the join of the links as Gaussian rational algebra

The map of the starting overlap (what the hypothesis `overlap` of the continuation asks, and which
theorem supplies each link) is the module doc of `StartOverlapLinks`. This module is the metric
algebra of the join at one point, for arbitrary terms in an arbitrary context.

The terms, at one point `v` of the unit disk (stage-one chart point `ζ₁ = v/8`, stage-zero chart
point `ζ₀ = (4+v)/8`, plane point `s`):

* `Mdl`: the value at `ζ₁` of the stage-one germ of the model (a truncated product);
* `Ψv`: the value of the rational model `Ψ` at `s`;   `Hv`: the value at `ζ₁` of the factor germ;
* `Av`: a rational for the anchor factor `2^(−ν)·2^(rs)`;
* `S`: the window side of the far-right identity at `s` (`FarRightValue.windowSide`), that is the
  transform of the density over the WHOLE range `y ≥ 1`;
* `T`: the transform at `s` of the node-source density over the nodes of the continuation, which
  start at `y = L + 1` (`L` the cutoff floor of the cofinal near bound);
* `Hd`: the head `S − T`, the transform of the density over `1 ≤ y < L + 1` (and the tail beyond
  the window);
* `W`: the value at `ζ₀` of the Taylor polynomial of the stage-zero window.

Results:

* `start_point_join`: from the five links

      `|Ψv·Hv − Mdl| ≤ ε₁/D`  (`model`),      `|Hv − Av| ≤ ε₃/D`  (`anchor`),
      `|Ψv − S| ≤ ε₄/D`  (`far`),   `|S − (T + Hd)| ≤ ε₅/D`  (`cut`),   `|Av·T − W| ≤ ε₆/D`  (`window`)

  and the caps `|Ψv| ≤ BΨ`, `|Av| ≤ BA`:

      `|Mdl − (W + Av·Hd)| ≤ (ε₁ + BΨ·ε₃ + BA·(ε₄ + ε₅) + ε₆)/D`.

  The model germ agrees with the window PLUS the anchored head `Av·Hd`.
* `start_point_overlap`: if moreover `|Av·Hd| ≤ ε₇/D` (`head`) and the total error is at most
  `2^-k` (`pay`), then `|Mdl − W| ≤ 2^-k`, the body of `FinitePolePilotTransfer.chartOverlap`.

Not proved here: every link is a hypothesis. `head` holds when the nodes start at `y = 1`
(`L = 0`, then `Hd` is the tail only). For the grid of the continuation `L ≥ 1` always
(`StartOverlapLinks`, section 1); then the anchored head is an entire function that nothing makes
small at the far-right centres, and `head` is not a consequence of any identity of the reference
proof.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.StartOverlapPoint

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalHorner (qadd qmul)
open GaussianRationalMetric (bounded distanceBounded qsub)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric distance_triangle_same
  distance_radius_mono)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRationalPowerDifference (distance_refl_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem distribute (a t h : PTm n) :
    Γ ⊢[PRAAx] qmul a (qadd t h) ≐ qadd (qmul a t) (qmul a h) := by ipra_gauss_eq

private theorem cancel_left (w a h : PTm n) :
    Γ ⊢[PRAAx] qsub (qadd w (qmul a h)) w ≐ qmul a h := by ipra_gauss_eq

private theorem radius_sum (a b c d : PTm n) : Γ ⊢[PRAAx] a+b+c+(d+zero) ≐ a+b+c+d := by ipra_ring

/-- **The join at one point, with the head displayed.** -/
theorem start_point_join (Mdl Ψv Hv Av S T Hd W ε₁ ε₃ ε₄ ε₅ ε₆ BΨ BA D : PTm n)
    (hD : Γ ⊢[PRAAx] le one D)
    (bΨ : Γ ⊢[PRAAx] bounded Ψv BΨ one) (bA : Γ ⊢[PRAAx] bounded Av BA one)
    (model : Γ ⊢[PRAAx] distanceBounded (qmul Ψv Hv) Mdl ε₁ D)
    (anchor : Γ ⊢[PRAAx] distanceBounded Hv Av ε₃ D)
    (far : Γ ⊢[PRAAx] distanceBounded Ψv S ε₄ D)
    (cut : Γ ⊢[PRAAx] distanceBounded S (qadd T Hd) ε₅ D)
    (window : Γ ⊢[PRAAx] distanceBounded (qmul Av T) W ε₆ D) :
    Γ ⊢[PRAAx] distanceBounded Mdl (qadd W (qmul Av Hd)) (ε₁+BΨ*ε₃+BA*(ε₄+ε₅)+ε₆) D := by
  have s1 := distance_symmetric _ _ _ _ hD model
  have s2 := distance_mul_left_one hD bΨ anchor
  have s3 := distance_congr (qmul_commutative Av Ψv) (distribute Av T Hd) (.eqRefl _) (.eqRefl _)
    (distance_mul_left_one hD bA (distance_triangle_same _ _ _ _ _ _ hD far cut))
  have s4 := GaussianNameArithmetic.sum_distance _ _ _ _ _ _ _ hD window
    (distance_refl_zero (qmul Av Hd) D hD)
  exact distance_congr (.eqRefl _) (.eqRefl _) (radius_sum _ _ _ _) (.eqRefl _)
    (distance_triangle_same _ _ _ _ _ _ hD
      (distance_triangle_same _ _ _ _ _ _ hD (distance_triangle_same _ _ _ _ _ _ hD s1 s2) s3) s4)

/-- **The body of the starting overlap at one point**, when the anchored head is small. -/
theorem start_point_overlap (Mdl Ψv Hv Av S T Hd W ε₁ ε₃ ε₄ ε₅ ε₆ ε₇ BΨ BA D k : PTm n)
    (hD : Γ ⊢[PRAAx] le one D)
    (bΨ : Γ ⊢[PRAAx] bounded Ψv BΨ one) (bA : Γ ⊢[PRAAx] bounded Av BA one)
    (model : Γ ⊢[PRAAx] distanceBounded (qmul Ψv Hv) Mdl ε₁ D)
    (anchor : Γ ⊢[PRAAx] distanceBounded Hv Av ε₃ D)
    (far : Γ ⊢[PRAAx] distanceBounded Ψv S ε₄ D)
    (cut : Γ ⊢[PRAAx] distanceBounded S (qadd T Hd) ε₅ D)
    (window : Γ ⊢[PRAAx] distanceBounded (qmul Av T) W ε₆ D)
    (head : Γ ⊢[PRAAx] bounded (qmul Av Hd) ε₇ D)
    (pay : Γ ⊢[PRAAx] le ((ε₁+BΨ*ε₃+BA*(ε₄+ε₅)+ε₆+ε₇)*unit k) (one*D)) :
    Γ ⊢[PRAAx] distanceBounded Mdl W one (unit k) := by
  have join := start_point_join Mdl Ψv Hv Av S T Hd W ε₁ ε₃ ε₄ ε₅ ε₆ BΨ BA D hD bΨ bA model anchor far
    cut window
  have back : Γ ⊢[PRAAx] distanceBounded (qadd W (qmul Av Hd)) W ε₇ D :=
    bound_congr (cancel_left W Av Hd).eqSymm (.eqRefl _) (.eqRefl _) head
  exact distance_radius_mono _ _ _ _ _ _ hD (unit_positive k) pay
    (distance_triangle_same _ _ _ _ _ _ hD join back)

#print axioms start_point_join
#print axioms start_point_overlap

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.StartOverlapPoint
