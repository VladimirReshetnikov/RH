import IPRADerivations.AnalyticNumberTheory.GRH.Completion.StartOverlapPoint
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianFieldTactics

/-!
# The starting overlap of the headed model at one point: Gaussian rational algebra

The terms, at one point `v` of the unit disk (`ζ₁ = v/8`, `ζ₀ = (4+v)/8`, plane point `s`), as in
`StartOverlapPoint`, with the first factor of the model split:

* `Mdl`: the value at `ζ₁` of the stage-one germ of the headed model (a truncated product);
* `Fv`: the value at `ζ₁` of the headed factor `G − Hp + Hm`; `Gv`: of the base germ `G`;
  `hd`: of the germ of the head, `Hp(ζ₁) − Hm(ζ₁)`; `split`: `Fv = Gv − hd` (exact);
* `Ψv`: the value of the rational model at `s`; `Hv`: of the factor germ; `Av`: the anchor value;
* `S`: the window side over the whole range `y ≥ 1`; `Tr`: the transform over the nodes of the
  window; `Hd`: the head of the cut, `S ≈ Tr + Hd`; `W`: the value at `ζ₀` of the stage-zero window.

* `headed_point_overlap`: from

      `|Fv·Hv − Mdl| ≤ ε₁/D` (`model`),  `|Gv − Ψv| ≤ ε₂/D` (`chart`),  `|Hv − Av| ≤ ε₃/D` (`anchor`),
      `|Ψv − S| ≤ ε₄/D` (`far`),  `|S − (Tr + Hd)| ≤ ε₅/D` (`cut`),  `|Av·Tr − W| ≤ ε₆/D` (`window`),
      `|hd − Hd| ≤ ε₈/D` (`headLink`),

  the caps `|Fv| ≤ BF`, `|Av| ≤ BA` and `(ε₁ + BF·ε₃ + BA·(ε₂ + ε₄ + ε₅ + ε₈) + ε₆)·2^k ≤ D`:
  `|Mdl − W| ≤ 2^-k`, the body of `FinitePolePilotTransfer.chartOverlap`. The proof is
  `StartOverlapPoint.start_point_overlap` with the first factor `Fv`, the transform `Tr` in the
  place of the whole-range side and the head `0`: `Fv ≈ Ψv − Hd ≈ Tr`. The smallness of the
  anchored head (`head` of `start_point_overlap`) is not asked; `headLink` stands in its place.

Not proved here: every link is a hypothesis.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeadGermPoint

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit)
open GaussianRationalDistanceOrder (distance_congr distance_triangle_same)
open GaussianRationalHorner (qadd qmul qzero)
open GaussianRationalMetric (bounded distanceBounded qsub)
open GaussianRationalReciprocal (bound_congr)
open StartOverlapPoint (start_point_overlap)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem regroup (g h t H' : PTm n) :
    Γ ⊢[PRAAx] qsub (qsub g (qadd t H')) (qsub h H') ≐ qsub (qsub g h) t := by ipra_gauss_eq

private theorem zero_right (t : PTm n) : Γ ⊢[PRAAx] qsub t t ≐ qsub t (qadd t qzero) := by ipra_gauss_eq

private theorem zero_product (a : PTm n) : Γ ⊢[PRAAx] qsub a a ≐ qmul a qzero := by ipra_gauss_eq

private theorem pay_shape (a b c d e f : PTm n) :
    Γ ⊢[PRAAx] a+b*c+d*e+f ≐ a+b*c+d*(e+zero)+f+zero := by ipra_ring

/-- **The body of the starting overlap of the headed model at one point.** `Fv`: the value of the
headed factor; `Gv`: of the base germ; `hd`: of the germ of the head; `Hd`: the head of the cut. -/
theorem headed_point_overlap (Mdl Fv Gv hd Ψv Hv Av S Tr Hd W ε₁ ε₂ ε₃ ε₄ ε₅ ε₆ ε₈ BF BA D k : PTm n)
    (hD : Γ ⊢[PRAAx] le one D)
    (bF : Γ ⊢[PRAAx] bounded Fv BF one) (bA : Γ ⊢[PRAAx] bounded Av BA one)
    (model : Γ ⊢[PRAAx] distanceBounded (qmul Fv Hv) Mdl ε₁ D)
    (split : Γ ⊢[PRAAx] Fv ≐ qsub Gv hd)
    (chart : Γ ⊢[PRAAx] distanceBounded Gv Ψv ε₂ D)
    (anchor : Γ ⊢[PRAAx] distanceBounded Hv Av ε₃ D)
    (far : Γ ⊢[PRAAx] distanceBounded Ψv S ε₄ D)
    (cut : Γ ⊢[PRAAx] distanceBounded S (qadd Tr Hd) ε₅ D)
    (window : Γ ⊢[PRAAx] distanceBounded (qmul Av Tr) W ε₆ D)
    (headLink : Γ ⊢[PRAAx] distanceBounded hd Hd ε₈ D)
    (pay : Γ ⊢[PRAAx] le ((ε₁+BF*ε₃+BA*(ε₂+ε₄+ε₅+ε₈)+ε₆)*unit k) (one*D)) :
    Γ ⊢[PRAAx] distanceBounded Mdl W one (unit k) := by
  have d1 : Γ ⊢[PRAAx] distanceBounded Gv (qadd Tr Hd) (ε₂+ε₄+ε₅) D :=
    distance_triangle_same _ _ _ _ _ _ hD (distance_triangle_same _ _ _ _ _ _ hD chart far) cut
  have d2 : Γ ⊢[PRAAx] bounded (qsub (qsub Gv (qadd Tr Hd)) (qsub hd Hd)) (ε₂+ε₄+ε₅+ε₈) D :=
    MetricTactics.bounded_difference_same hD d1 headLink
  have far' : Γ ⊢[PRAAx] distanceBounded Fv Tr (ε₂+ε₄+ε₅+ε₈) D :=
    distance_congr split.eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _)
      (bound_congr (regroup Gv hd Tr Hd) (.eqRefl _) (.eqRefl _) d2)
  have rT : Γ ⊢[PRAAx] distanceBounded Tr Tr zero D := MetricTactics.distance_refl hD
  have rA : Γ ⊢[PRAAx] distanceBounded Av Av zero D := MetricTactics.distance_refl hD
  have cut' : Γ ⊢[PRAAx] distanceBounded Tr (qadd Tr qzero) zero D :=
    bound_congr (zero_right Tr) (.eqRefl _) (.eqRefl _) rT
  have head' : Γ ⊢[PRAAx] bounded (qmul Av qzero) zero D :=
    bound_congr (zero_product Av) (.eqRefl _) (.eqRefl _) rA
  exact start_point_overlap Mdl Fv Hv Av Tr Tr qzero W ε₁ ε₃ (ε₂+ε₄+ε₅+ε₈) zero ε₆ zero BF BA D k hD bF bA
    model anchor far' cut' window head'
    (le_congr (congrMul (pay_shape ε₁ BF ε₃ BA (ε₂+ε₄+ε₅+ε₈) ε₆) (.eqRefl _)) (.eqRefl _) pay)

#print axioms headed_point_overlap

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeadGermPoint
