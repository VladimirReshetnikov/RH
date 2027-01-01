import IPRADerivations.Analysis.Inequalities.NonnegativeArithmetic.QuadraticExponentialBudget
import IPRADerivations.Analysis.Integration.Gaussian.Bounds.GaussianWeightedRows
import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalLogarithmTest

/-! # A common bound for the grid coefficient and its logarithm

A uniform magnitude bound A controls the squared coefficient by A².
The dyadic comparison for A² works at every positive logarithm scale.
The sample version leaves one unit of error above the exponential. -/

set_option autoImplicit false
set_option maxHeartbeats 520000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.GaussianGridMatrix

open_ipra
open GaussianCoefficientNameBounds (bounded_radius_mono_one)
open GaussianEuclideanDistanceName (fraction subst_fraction)
open GaussianRationalMetric (bounded subst_bounded)
open PolynomialBisection (zle_refl)
open QuadraticExponentialBudget (cap cap_square sample_cost)
open RationalLogarithmRate (under under_dyadic_scaled)

variable {n : ℕ} {Γ : List (Fm PTm n)} {G : PTm 2}
  {N z A B W R x K i : PTm n}

def boundedWeights (G : PTm 2) (N z A : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    bounded (inst2 G (var 0) (Syn.shift z)) (Syn.shift A) one)

ipra_subst boundedWeights

theorem boundedWeights_at (h : Γ ⊢[PRAAx] boundedWeights G N z A)
    (hi : Γ ⊢[PRAAx] lt i N) : Γ ⊢[PRAAx] bounded (inst2 G i z) A one := by
  ipra_elim h at i with [hi] using [boundedWeights,subst_bounded,subst_inst2]

theorem boundedWeights_mono (hab : Γ ⊢[PRAAx] le A B)
    (h : Γ ⊢[PRAAx] boundedWeights G N z A) : Γ ⊢[PRAAx] boundedWeights G N z B := by
  unfold boundedWeights
  ipra_enter [hi] with [hab]
  exact bounded_radius_mono_one hab (h.allOpen.wk.impE hi)

theorem weights_of_bounded (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
    bounded (inst2 G (var 0) (Syn.shift z)) (Syn.shift A) (Syn.shift B))) :
    Γ ⊢[PRAAx] weights G N z (fraction (A*A) (B*B)) := by
  unfold weights
  ipra_enter [hi] using [subst_fraction]
  exact h.allOpen.wk.impE hi

theorem weights_under (hR : Γ ⊢[PRAAx] le one R) (hA : Γ ⊢[PRAAx] le one A)
    (hsize : Γ ⊢[PRAAx] le (A*A) (pw two W)) (h : Γ ⊢[PRAAx] boundedWeights G N z A) :
    Γ ⊢[PRAAx] weights G N z (fraction (A*A) one) ⋏ under (A*A) one R (ZT.ofNat (R*W)) := by
  have sq : Γ ⊢[PRAAx] weights G N z (fraction (A*A) (one*one)) := by
    apply weights_of_bounded
    ipra_enter [hi] using [subst_bounded,subst_inst2,one]
    exact h.allOpen.wk.impE hi
  ipra_rw [one_mul one] at sq using [subst_weights,subst_fraction]
  exact .andI sq (under_dyadic_scaled hR (Common.one_le_mul A A hA hA) hsize (zle_refl _))

theorem weights_cap (hR : Γ ⊢[PRAAx] le one R) (hx : Γ ⊢[PRAAx] le (num 18) x)
    (h : Γ ⊢[PRAAx] boundedWeights G N z (cap x)) :
    Γ ⊢[PRAAx] weights G N z (fraction (cap x * cap x) one) ⋏
      under (cap x * cap x) one R (ZT.ofNat (R*pw x (num 50))) :=
  weights_under hR (pw_one_le Common.one_le_two _) (cap_square hx) h

theorem weights_sample (hR : Γ ⊢[PRAAx] le one R) (hx : Γ ⊢[PRAAx] le (num 18) x)
    (hk : Γ ⊢[PRAAx] le K (num 4*pw x (num 49)))
    (h : Γ ⊢[PRAAx] boundedWeights G N z (pw (num 3) K + one)) :
    Γ ⊢[PRAAx] weights G N z (fraction (cap x * cap x) one) ⋏
      under (cap x * cap x) one R (ZT.ofNat (R*pw x (num 50))) :=
  weights_cap hR hx (boundedWeights_mono (sample_cost hk) h)

#print axioms subst_boundedWeights
#print axioms boundedWeights_at
#print axioms boundedWeights_mono
#print axioms weights_of_bounded
#print axioms weights_under
#print axioms weights_cap
#print axioms weights_sample

end LeanProofs.IPRA.Analysis.GaussianGridMatrix
