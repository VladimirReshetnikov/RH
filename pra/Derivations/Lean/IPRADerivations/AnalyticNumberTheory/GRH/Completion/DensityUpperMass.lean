import IPRADerivations.AnalyticNumberTheory.GRH.Completion.DensityUpperCap
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.NormalisedJoinStep
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.JoinNoGoMass
import IPRADerivations.Analysis.Exponential.FiniteSeries.Products.GaussianScalarExponentialProductTail

/-!
# An upper bound for the mass of the normalised split quadrature

Notation of `AnchoredChainGrid` and `NormalisedJoinStep`: the split weight of the node `i` is
`w_i = ρ_i(gd) · (1/a_i) · κ_i(gk)` (density and node `a_i = b + o + i` of the grid `gd` over its
dyadic denominator `b`, kernel of the grid `gk`), and the normalised weight is
`w̃_i = w_i · 2^(-ν(snd y))`. The quadrature at displacement zero is the total mass
`S̃_M = ∑_(i<M) w̃_i` (`sum (normWeight ν gd gk) M y`), the zeroth Taylor coefficient of the
normalised quadrature.

With the density cap `ρ_i ≤ a_i (2 + L + c₊)/b` of `DensityUpperCap` (all nodes of the window below
`2^L b`) the Jacobian `1/a_i` cancels the node, so every weight is at most `(2 + L + c₊) K / b` once
the kernel is at most `K`.

Proved here, as object derivations for free terms:

* `weight_cap`: one node `i < M`: `|w_i| ≤ (2 + L + c₊) K / b`, under `sourceReady` of `gd`, the
  node range `b + o + M ≤ 2^L b` (`nodeRange`) and `|κ_i| ≤ K`;
* `norm_weight_cap`: the same for `w̃_i` with the denominator `b · 2^ν`;
* `norm_mass_cap`: the window: `|S̃_M| ≤ M (2 + L + c₊) K / (b 2^ν)`, under `sourceReady`,
  `nodeRange` and the kernel cap `kernelCap gk M y K` (`|κ_i| ≤ K` for every `i < M`).

Neither the near rows nor positivity are used.

Not proved here: the kernel cap `kernelCap` is an explicit hypothesis of `norm_mass_cap` (the upper
companion of `JoinNoGoMass.kernelFloor`). It is a statement about the sampled exponential
`sample(q, a_i, b', J, W)` of the kernel at its clock `q`, whose target `(b'/a_i)^(J/W)` is at most
`1` on a window above the anchor `b'`; the tree proves `|sample^W - target| ≤ cost/2^q`
(`PrimeRemainderPositiveLaplaceRationalExponential.sample_power_error`, for the plain sample) but no
absolute bound of the representative sample used by `kernel`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.DensityUpperMass

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded)
open GaussianRationalFiniteSum (sum)
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (bounded)
open GaussianRationalReciprocal (bounded_product)
open GaussianScalarExponentialProductTail (termsBounded subst_termsBounded term_bound_at sum_bound)
open PrimeRemainderDyadicLaplaceQuadrature (Grid nodeNum nodeDen kernel sourceReady subst_sourceReady)
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)
open AnchoredChainGrid (splitWeight splitWeightBody split_weight_body_at)
open NormalisedJoinStep (scaleBody scaledBody normWeight scale_body_at scaled_body_at)
open JoinNoGoMass (kernelBody kernel_body_at)
open DensityUpperCap (density_cap bounded_rescale)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### Hypotheses on the window -/

/-- **The kernel cap** on the window `M`: `|κ_i| ≤ K` for every `i < M`. -/
abbrev kernelCap (g : Grid) (M y K : PTm n) : Fm PTm n := termsBounded (kernelBody g) M y K one

/-- **The node range** of the window `M`: `b + o + M ≤ 2^L b`, so every node `a_i`, `i < M`, has
`a_i/b ≤ 2^L`. -/
def nodeRange (g : Grid) (M L y : PTm n) : Fm PTm n :=
  le (nodeDen g y+(scalarAt g.offset y+M)) (pw two L*nodeDen g y)
ipra_subst nodeRange [nodeDen, subst_scalarAt]

/-! ### One node -/

/-- **One split weight**: `|w_i| ≤ (2 + L + c₊) K / b`. -/
theorem weight_cap (gd gk : Grid) (i M L y K : PTm n) (hi : Γ ⊢[PRAAx] lt i M)
    (hs : Γ ⊢[PRAAx] sourceReady gd y) (hr : Γ ⊢[PRAAx] nodeRange gd M L y)
    (hk : Γ ⊢[PRAAx] bounded (kernel gk i y) K one) :
    Γ ⊢[PRAAx] bounded (splitWeight gd gk i y) ((two+L+scalarAt gd.centerPos y)*K) (nodeDen gd y) := by
  let a := nodeNum gd i y
  let b := nodeDen gd y
  let C := two+L+scalarAt gd.centerPos y
  have hb : Γ ⊢[PRAAx] le one b := unit_positive _
  have ha1 : Γ ⊢[PRAAx] le one a := le_trans hb (le_add_right _ _)
  have hai : Γ ⊢[PRAAx] le a (pw two L*b) :=
    le_trans (add_le_add_left b (add_le_add_left (scalarAt gd.offset y) (le_of_lt hi))) hr
  have hρ := density_cap gd i y L hs hai
  have hJ : Γ ⊢[PRAAx] bounded (radiusPoint one a) one a := radius_bounded one a ha1
  have hJκ := bounded_product _ _ one a K one ha1 (le_refl one) hJ hk
  have ha1' : Γ ⊢[PRAAx] le one (a*one) := Common.one_le_mul _ _ ha1 (le_refl one)
  have hw := bounded_product _ _ (a*C) b (one*K) (a*one) hb ha1' hρ hJκ
  have e : Γ ⊢[PRAAx] (a*C*(one*K))*b ≐ (C*K)*(b*(a*one)) := by ipra_ring
  exact bounded_rescale _ _ _ _ _ (Common.one_le_mul _ _ hb ha1') hb hw (le_congr (.eqRefl _) e (le_refl _))

/-- **One normalised weight**: `|w̃_i| ≤ (2 + L + c₊) K / (b 2^ν)`. -/
theorem norm_weight_cap (ν : PTm 1) (gd gk : Grid) (i M L y K : PTm n) (hi : Γ ⊢[PRAAx] lt i M)
    (hs : Γ ⊢[PRAAx] sourceReady gd y) (hr : Γ ⊢[PRAAx] nodeRange gd M L y)
    (hk : Γ ⊢[PRAAx] bounded (kernel gk i y) K one) :
    Γ ⊢[PRAAx] bounded (inst2 (normWeight ν gd gk) i y) ((two+L+scalarAt gd.centerPos y)*K*one)
      (nodeDen gd y*pw two (scalarAt ν (sndT y))) := by
  show Γ ⊢[PRAAx] bounded (inst2 (scaledBody ν (splitWeightBody gd gk)) i y) _ _
  rw [scaled_body_at, split_weight_body_at, scale_body_at]
  have h2 : Γ ⊢[PRAAx] le one (pw two (scalarAt ν (sndT y))) := pw_one_le Common.one_le_two _
  exact bounded_product _ _ _ _ one _ (unit_positive _) h2 (weight_cap gd gk i M L y K hi hs hr hk)
    (radius_bounded one _ h2)

/-! ### The window -/

/-- **The mass of the normalised split quadrature on the window `M`**:
`|∑_(i<M) w̃_i| ≤ M (2 + L + c₊) K / (b 2^ν)`. -/
theorem norm_mass_cap (ν : PTm 1) (gd gk : Grid) (M L y K : PTm n)
    (hs : Γ ⊢[PRAAx] sourceReady gd y) (hr : Γ ⊢[PRAAx] nodeRange gd M L y)
    (kcap : Γ ⊢[PRAAx] kernelCap gk M y K) :
    Γ ⊢[PRAAx] bounded (sum (normWeight ν gd gk) M y) (M*((two+L+scalarAt gd.centerPos y)*K*one))
      (nodeDen gd y*pw two (scalarAt ν (sndT y))) := by
  have hB : Γ ⊢[PRAAx] le one (nodeDen gd y*pw two (scalarAt ν (sndT y))) :=
    Common.one_le_mul _ _ (unit_positive _) (pw_one_le Common.one_le_two _)
  refine sum_bound _ M y _ _ hB ?_
  unfold termsBounded
  ipra_enter [hi] with [hs, hr, kcap] using [subst_sourceReady, subst_nodeRange, subst_termsBounded]
  have hk := term_bound_at _ _ _ _ _ (var 0) kcap hi
  rw [kernel_body_at] at hk
  simpa [Syn.shift, subst_scalarAt, nodeDen] using
    norm_weight_cap ν gd gk (var 0) (Syn.shift M) (Syn.shift L) (Syn.shift y) (Syn.shift K) hi hs hr hk

#print axioms weight_cap
#print axioms norm_weight_cap
#print axioms norm_mass_cap

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.DensityUpperMass
