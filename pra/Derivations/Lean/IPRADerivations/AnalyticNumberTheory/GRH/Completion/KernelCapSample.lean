import IPRADerivations.AnalyticNumberTheory.GRH.Completion.KernelCapRoot

/-!
# An absolute upper bound for the representative kernel sample

Notation of `PrimeRemainderPositiveLaplaceRationalExponential` and
`PrimeRemainderPositiveLaplaceExponentialRepresentative`: for naturals `a, b ≥ 1`, `J` and `W ≥ 1`
the target is `t = (b/a)^J` (`target a b J`), the plain sample `sample(p, a, b, J, W)` is the
sample at the clock `p` of a name of `exp((J/W) log(b/a))`, and the representative sample used by
the kernel is

  `κ = sample_rep(q, a, b, J, W) = |s|²`,   `s = sample(p', a, b, J, 2W)`,

the embedded squared norm of the plain sample of the half exponent at the clock
`p' = squarePrecision(q) ≥ q` of the squared-norm name (`GaussianExponentialRealPart.square_sample`).

Proved here, as object derivations for free terms:

* `rep_square`: `κ = embed(qnormSq s)` (literal identity of programs);
* `half_clock_le`: `q ≤ p'`;
* `target_bounded`: `|t| ≤ 1` when `1 ≤ b ≤ a`;
* `half_sample_cap`: `|s| ≤ 2`, from `sample_power_error` (`|s^(2W) - t| ≤ cost/2^(p')`,
  `cost = powerCost(a, b, J, 2W)`), the **kernel-clock guard** `cost ≤ 2^q`, `|t| ≤ 1` (so
  `|s^(2W)| ≤ 2`) and `root_cap` (`2W ≥ 2`);
* `sample_cap`: **`0 ≤ κ ≤ 4`**, i.e. `|κ| ≤ 2 · 2`.

Not proved here: nothing is assumed beyond the displayed hypotheses; the guard
`powerCost(a, b, J, 2W) ≤ 2^q` is an explicit hypothesis (it is paid by a large kernel clock).
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.KernelCapSample

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianDominantPairAlgebra (radius_bounded)
open GaussianRationalMetric (qnormSq bounded)
open GaussianRationalReciprocal (power power_canonical bound_congr)
open RationalGaussianEmbedding (embed)
open PrimeRemainderPositiveLaplaceRationalExponential (target powerCost sample_power_error)
open DensityUpperCap (bounded_rescale)
open KernelCapRoot (root_cap norm_square_bounded near_bounded)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (Q.mk Γ t)

/-- The clock `p'` at which the squared-norm name reads the plain sample of the half exponent. -/
def halfClock (q a b J W : PTm n) : PTm n :=
  GaussianExponentialRealPart.squarePrecision PrimeRemainderPositiveLaplaceRationalExponential.nameF q
    (PrimeRemainderPositiveLaplaceRationalExponential.data a b J (two*W))

/-- The plain sample `s` of the half exponent `J/(2W)` at the clock `p'`. -/
def halfSample (q a b J W : PTm n) : PTm n :=
  PrimeRemainderPositiveLaplaceRationalExponential.sample (halfClock q a b J W) a b J (two*W)

/-- `κ = |s|²`. -/
theorem rep_square (q a b J W : PTm n) :
    Γ ⊢[PRAAx] PrimeRemainderPositiveLaplaceExponentialRepresentative.sample q a b J W ≐
      embed (qnormSq (halfSample q a b J W)) :=
  GaussianExponentialRealPart.square_sample _ _ _

/-- `q ≤ p'`. -/
theorem half_clock_le (q a b J W : PTm n) : Γ ⊢[PRAAx] le q (halfClock q a b J W) := le_add_right _ _

/-- `|(b/a)^J| ≤ 1` when `1 ≤ b ≤ a`. -/
theorem target_bounded (a b J : PTm n) (ha : Γ ⊢[PRAAx] le one a) (hba : Γ ⊢[PRAAx] le b a) :
    Γ ⊢[PRAAx] bounded (target a b J) one one :=
  bounded_rescale _ _ _ _ _ (pw_one_le ha J) (le_refl one) (radius_bounded (pw b J) (pw a J) (pw_one_le ha J))
    (le_congr (Common.mul_one_right _).eqSymm (one_mul _).eqSymm (pw_le_pw J hba))

/-- **The plain sample of the half exponent is at most `2`** under the kernel-clock guard. -/
theorem half_sample_cap (q a b J W : PTm n) (ha : Γ ⊢[PRAAx] le one a) (hb : Γ ⊢[PRAAx] le one b)
    (hba : Γ ⊢[PRAAx] le b a) (hW : Γ ⊢[PRAAx] le one W)
    (guard : Γ ⊢[PRAAx] le (powerCost a b J (two*W)) (unit q)) :
    Γ ⊢[PRAAx] bounded (halfSample q a b J W) two one := by
  let p := halfClock q a b J W
  have hw2 : Γ ⊢[PRAAx] le one (two*W) := by ipra_le 2*sl hW+1
  have hk : Γ ⊢[PRAAx] le two (two*W) := by ipra_le 2*sl hW
  have err := sample_power_error p a b J (two*W) ha hb hw2
  have hp : Γ ⊢[PRAAx] le (unit q) (unit p) := GaussianExponentialReference.unit_monotone (half_clock_le q a b J W)
  have near := near_bounded _ _ _ _ (power_canonical _ _) (unit_positive p) (target_bounded a b J ha hba) err
    (le_trans guard hp)
  exact root_cap _ _ hk (bound_congr (.eqRefl _) (by ipra_ring) (.eqRefl _) near)

/-- **The representative kernel sample is at most `4`** under the kernel-clock guard. -/
theorem sample_cap (q a b J W : PTm n) (ha : Γ ⊢[PRAAx] le one a) (hb : Γ ⊢[PRAAx] le one b)
    (hba : Γ ⊢[PRAAx] le b a) (hW : Γ ⊢[PRAAx] le one W)
    (guard : Γ ⊢[PRAAx] le (powerCost a b J (two*W)) (unit q)) :
    Γ ⊢[PRAAx] bounded (PrimeRemainderPositiveLaplaceExponentialRepresentative.sample q a b J W) (two*two) one :=
  bound_congr (rep_square q a b J W).eqSymm (.eqRefl _) (.eqRefl _)
    (norm_square_bounded _ _ (half_sample_cap q a b J W ha hb hba hW guard))

#print axioms rep_square
#print axioms target_bounded
#print axioms half_sample_cap
#print axioms sample_cap

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.KernelCapSample
