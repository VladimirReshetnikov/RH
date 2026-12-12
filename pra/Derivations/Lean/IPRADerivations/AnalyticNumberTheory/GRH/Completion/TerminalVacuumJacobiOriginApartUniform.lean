import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiCoefficient
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiNormalizedLaw
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.GaussianRationalLowerOrder

/-! The normalization denominators are uniformly separated at the actual
CM Gaussian snapshots. Their reciprocal radius depends only on the
discriminant parameter, independently of coefficient or origin clocks. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiOriginApartUniform

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit)
open GaussianFactorBudget (power_positive power_monotone_length)
open GaussianRationalLowerOrder (lower_mono)
open TerminalVacuumJacobiCoefficient (coefficient_range denominator numerator)
open TerminalVacuumJacobiNormalizedLaw (inverseBudget)
open TerminalVacuumJacobiNormalizer (gaussianClock phaseFloor nonzero_normalizer)
open TerminalVacuumJacobiOrigin (normalizer timeDenominator)
open TerminalVacuumJacobiOriginSchedule (ceiling lowerDenominator denominator_positive)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def cap (d : PTm n) := two*(num 32*pw (num 3) (succ d))

theorem cap_positive (d : PTm n) : Γ ⊢[PRAAx] le one (cap d) :=
  Common.one_le_mul _ _ Common.one_le_two (Common.one_le_mul _ _ (by ipra_le!) (power_positive _ _ (by ipra_le!)))

private theorem ceiling_bound (c e d : PTm n)
    (he : Γ ⊢[PRAAx] le one e) (upper : Γ ⊢[PRAAx] le c ((two*d)*e)) :
    Γ ⊢[PRAAx] le (ceiling c e) (succ d) := by
  let E := timeDenominator e
  let Q := quo c E
  have hE := denominator_positive e he
  have pos := Common.pos_of_one_le' E hE
  have quot : Γ ⊢[PRAAx] le (E*Q) c := le_of_eq_add ((div_mod_at (x := c) pos).andE₁)
  have wide : Γ ⊢[PRAAx] le ((two*d)*e) (E*d) := by
    unfold E timeDenominator
    ipra_le!
  have clear : Γ ⊢[PRAAx] le Q d :=
    mul_le_cancel_at (Common.pos_of_one_le hE) (le_trans quot (le_trans upper wide))
  exact le_congr (by unfold ceiling; change Γ ⊢[PRAAx] one+Q ≐ succ Q; ipra_ring)
    (by ipra_ring) (add_le_add_left one clear)

/-- The actual original origin value is separated by the same
discriminant-dependent radius at every paid snapshot and every cutoff. -/
theorem apart_at (d r p q L : PTm n) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (hp : Γ ⊢[PRAAx] le (phaseFloor n) p)
    (hq : Γ ⊢[PRAAx] le (gaussianClock (numerator d r) (denominator r) L) (unit q)) :
    Γ ⊢[PRAAx] GaussianNameReciprocal.lower (normalizer p q (numerator d r) (denominator r) (succ L)) (cap d) := by
  let c := numerator d r
  let e := denominator r
  let z := normalizer p q c e (succ L)
  let B := inverseBudget c e
  have h := coefficient_range d r hd
  have range := ceiling_bound c e d h.andE₁ h.andE₂.andE₂
  have low := nonzero_normalizer p q c e L h.andE₁ h.andE₂.andE₁ hp hq
  have raise := power_monotone_length (num 3) (ceiling c e) (succ d) (by ipra_le!) range
  have fit : Γ ⊢[PRAAx] le B (cap d) := mul_le_mul_left two (mul_le_mul_left (num 32) raise)
  have hb : Γ ⊢[PRAAx] le one B :=
    Common.one_le_mul _ _ Common.one_le_two (Common.one_le_mul _ _ (by ipra_le!) (power_positive _ _ (by ipra_le!)))
  have scaled : Γ ⊢[PRAAx] le (one*B) (num 42*cap d) := by
    ipra_le sl fit+41*Groth.ι (Q.mk Γ (cap d))
  exact lower_mono z (num 42) B one (cap d) hb (cap_positive d) scaled low

#print axioms apart_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiOriginApartUniform
