import IPRADerivations.Core.CommonLemmas
import IPRADerivations.Core.SumOrder

/-!
# Natural distance, signed pairs and finite sums

`Core/CommonLemmas` proves the scalar laws for `absd a b`, the sum of the two
truncated differences. Here we compare signed pairs and finite sums.

* `absd_cross` bounds one signed pair by the other and their distance.
* `absd_sum`: `|Σ f − Σ g| ≤ Σ |f − g|` for two sum bodies with a common parameter.
-/

namespace LeanProofs.IPRA.Foundations.NaturalDistance

open_ipra

set_option autoImplicit false

section

variable {k : ℕ} {Γ : List (Fm PTm k)}

/-- A common shift cancels before factoring out the scale. -/
theorem absd_scale_shift (T x y K : PTm k) :
    Γ ⊢[PRAAx] absd (T * x + K) (T * y + K) ≐ T * absd x y :=
  (absd_shift_eq (T * x) (T * y) K).eqTrans (absd_scale_eq T x y)

/-- For signed pairs `u = PM − MM` and `v = PN − MN`, we have `|v| ≤ |u| + |u − v|`. -/
theorem absd_cross (PM MM PN MN : PTm k) :
    Γ ⊢[PRAAx] le (absd PN MN) (absd PM MM + absd (PM + MN) (MM + PN)) := by
  refine le_congr ?_ ?_ (absd_triangle (MM + PN) (PM + MN) (MM + MN))
  · exact (absd_congr (add_comm _ _) (add_comm _ _)).eqTrans (absd_shift_eq PN MN MM)
  · exact (add_comm _ _).eqTrans (congrAdd (absd_shift_eq PM MM MN) (absd_symm _ _))

/-- Triangle inequality for the distances between three signed pairs. -/
theorem absd_pair_triangle (a b c d e f : PTm k) :
    Γ ⊢[PRAAx] le (absd (a + f) (b + e)) (absd (a + d) (b + c) + absd (c + f) (d + e)) :=
  le_congr ((absd_congr (by ipra_ring) (by ipra_ring)).eqTrans (absd_shift_eq (a + f) (b + e) (c + d)))
    (.eqRefl _) (absd_add (a + d) (c + f) (b + c) (d + e))

/-- Use any upper bound on `|u − v|` as the error term. -/
theorem absd_cross_le {PM MM PN MN B : PTm k} (h : Γ ⊢[PRAAx] le (absd (PM + MN) (MM + PN)) B) :
    Γ ⊢[PRAAx] le (absd PN MN) (absd PM MM + B) :=
  le_trans (absd_cross PM MM PN MN) (add_le_add_left _ h)

/-- Transfer a lower bound on a scaled absolute value across a bounded change. -/
theorem absd_transfer {PM MM PN MN B D E : PTm k}
    (h : Γ ⊢[PRAAx] le E (D * absd PN MN))
    (err : Γ ⊢[PRAAx] le (absd (PM + MN) (MM + PN)) B) :
    Γ ⊢[PRAAx] le E (D * absd PM MM + D * B) :=
  le_trans h (le_congr (.eqRefl _) (mul_add _ _ _) (mul_le_mul_left D (absd_cross_le err)))

end

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- `|f − g|` as a body. -/
abbrev adB (f g : PTm 2) : PTm 2 := absd f g

theorem inst2_adB (f g : PTm 2) (k y : PTm n) : inst2 (adB f g) k y = absd (inst2 f k y) (inst2 g k y) := by
  simp only [inst2, adB, absd, Common.ad, PTm.subst_add, PTm.subst_monus]

/-- `|Σ_{k<N} f(k) − Σ_{k<N} g(k)| ≤ Σ_{k<N} |f(k) − g(k)|`. -/
theorem absd_sum (f g : PTm 2) (N y : PTm n) :
    Γ ⊢[PRAAx] le (absd (ap2 (sumF f) N y) (ap2 (sumF g) N y)) (ap2 (sumF (adB f g)) N y) := by
  refine absd_le ?_ ?_
  · refine le_congr (.eqRefl _) (sum_add g (adB f g) N y)
      (sum_le_params f (addBody g (adB f g)) y y N (.allI (.impI ?_)))
    rw [inst2_addBody, inst2_adB]
    exact le_absd_l _ _
  · refine le_congr (.eqRefl _) (sum_add f (adB f g) N y)
      (sum_le_params g (addBody f (adB f g)) y y N (.allI (.impI ?_)))
    rw [inst2_addBody, inst2_adB]
    exact le_absd_r _ _

end LeanProofs.IPRA.Foundations.NaturalDistance

-- Keep the names originally used for the Selberg inequalities.
namespace LeanProofs.IPRA.AnalyticNumberTheory.AbsDiff
export LeanProofs.IPRA.Foundations.NaturalDistance
  (absd absd_le le_absd_l le_absd_r absd_symm absd_congr absd_triangle absd_shift_eq
   absd_add absd_shift absd_scale_eq absd_scale scale_absd adB inst2_adB absd_sum)
end LeanProofs.IPRA.AnalyticNumberTheory.AbsDiff

export_ipra Foundations.NaturalDistance (absd absd_le absd_sum adB inst2_adB le_absd_l le_absd_r scale_absd)

-- Original names used in the character certificates.
namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH
export LeanProofs.IPRA.Foundations.NaturalDistance (absd_scale_shift absd_cross_le)
end LeanProofs.IPRA.AnalyticNumberTheory.GRH
