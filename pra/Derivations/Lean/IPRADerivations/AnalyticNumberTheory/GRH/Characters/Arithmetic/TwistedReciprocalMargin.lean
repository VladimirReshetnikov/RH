import IPRADerivations.Foundations.BoundedSumSearch
import IPRADerivations.AnalyticNumberTheory.DirichletCharacters.Real.QuadraticSmoothingReciprocal
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.MeanZeroBridge

/-!
# The literal twisted quadratic character has a finite reciprocal margin

The CRT product formula gives equal positive and negative counts over
a full period of the twist. Applying the mean-zero margin directly
avoids searching for a negative residue.
The independent bounded search below also exhibits such a residue.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open_ipra exports
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (eq_of_eqb_ne)
open LeanProofs.IPRA.Foundations.BoundedReflection (wit wit_of_sum_ne_zero one_ne_zero)

set_option autoImplicit false

variable {k : ℕ} {Γ : List (Fm PTm k)}

/-- Search the actual negative table of the twisted character below its modulus. -/
def twistedNegativeUnit (d Q : PTm k) : PTm k := wit quadTwistM (d * Q) (quadTwistPar d Q)

/-- For an odd prime coprime to the principal modulus, the bounded search returns a negative unit. -/
theorem twisted_negative_unit {d Q : PTm k} (hp : Γ ⊢[PRAAx] Primes.prime d)
    (ho : Γ ⊢[PRAAx] par d ≐ one) (hQ : Γ ⊢[PRAAx] le one Q) (hc : Γ ⊢[PRAAx] gcd Q d ≐ one) :
    let u := twistedNegativeUnit d Q
    let q := d * Q
    let t := quadTwistPar d Q
    Γ ⊢[PRAAx] lt u q ⋏ (gcd u q ≐ one) ⋏
      (inst2 quadTwistP u t ≐ zero) ⋏ (inst2 quadTwistM u t ≐ one) := by
  intro u q t
  have hq : Γ ⊢[PRAAx] le two q :=
    le_trans hp.andE₁ (le_congr (Common.mul_one_right _) (.eqRefl _) (mul_le_mul_left d hQ))
  have pos : Γ ⊢[PRAAx] le one (ap2 (sumF quadTwistM) q t) :=
    le_congr (twist_oneP hp hQ) (twist_mean hp ho hQ hc)
      (sum_term_le quadTwistP (Euler.rem_lt hq one))
  have found := wit_of_sum_ne_zero quadTwistM (OrderTactics.ne_zero_of_one_le pos)
  have hu : Γ ⊢[PRAAx] lt u q := found.andE₁
  have bits : Γ ⊢[PRAAx] le (inst2 quadTwistP u t + inst2 quadTwistM u t) one := by
    ipra_elim (twist_bound hp hQ) at u with [hu] using [subst_inst2]
  have factor : Γ ⊢[PRAAx] inst2 quadTwistM u t ≐ inst2 gaUnitB u q * inst2 quadTwistM u t := by
    ipra_elim (twist_unit_factorM hp hQ) at u with [hu] using [subst_inst2]
  have minusOne := le_antisymm (le_trans (le_add_left _ _) bits)
    (OrderTactics.one_le_of_ne_zero found.andE₂)
  have plusZero := le_antisymm
    (le_of_add_le_add_right (le_congr (congrAdd (.eqRefl _) minusOne) (zero_add one).eqSymm bits))
    (zero_le _)
  have unit : Γ ⊢[PRAAx] gcd u q ≐ one := by
    refine eq_of_eqb_ne (.impI ?_)
    have z : (eqb (gcd u q) one ≐ zero) :: Γ ⊢[PRAAx] inst2 gaUnitB u q ≐ zero := by
      rw [inst2_gaUnitB]
      exact Prf.hyp0
    exact one_ne_zero _ (minusOne.wk.eqSymm.eqTrans (factor.wk.eqTrans (mul_eq_zero_of_left z)))
  exact .andI hu (.andI unit (.andI plusZero minusOne))

/-- The full product modulus is an admissible choice of `L`. -/
theorem twist_period_succ_le {d Q : PTm k} (hd : Γ ⊢[PRAAx] le two d) (hQ : Γ ⊢[PRAAx] le one Q) :
    Γ ⊢[PRAAx] le (succ (half d * Totient.phi Q)) (d * Q) :=
  smoothing_count_cutoff (le_trans hd (le_congr (Common.mul_one_right _) (.eqRefl _) (mul_le_mul_left d hQ)))
    (twist_period_mass d Q)

/-- The reciprocal margin for a principal twist with either sign occurring
`⌊d/2⌋ · φ(Q)` times in one period. -/
theorem twisted_finite_reciprocal_margin_of_count {d Q L Y : PTm k} (hp : Γ ⊢[PRAAx] Primes.prime d)
    (ho : Γ ⊢[PRAAx] par d ≐ one) (hQ : Γ ⊢[PRAAx] le one Q) (hc : Γ ⊢[PRAAx] gcd Q d ≐ one)
    (hL : Γ ⊢[PRAAx] le (succ (half d * Totient.phi Q)) L)
    (hY : Γ ⊢[PRAAx] le (num 4 * (L * L)) Y) :
    let q := d * Q
    let t := quadTwistPar d Q
    let T := (reciprocalCharacter quadTwistP quadTwistM).sum Y (pairT Y (pairT q t))
    Γ ⊢[PRAAx] le (num 3 * fact Y + num 8 * L * T.neg) (num 8 * L * T.pos) := by
  obtain ⟨hP, hM, hb, h1P, h1M⟩ := twist_char hp ho hQ
  have hq := rcc_one_le_mod (rcc_prime_one_le hp) hQ (.eqRefl (d * Q))
  exact real_char_finite_reciprocal_margin_of_count quadTwistP quadTwistM hq hP hM hb h1P h1M
    (twist_mean hp ho hQ hc) (le_congr (congrSucc (twist_period_count hp ho hQ hc)).eqSymm (.eqRefl _) hL) hY

/-- The factorial-cleared margin at the full product modulus. -/
theorem twisted_finite_reciprocal_margin {d Q Y : PTm k} (hp : Γ ⊢[PRAAx] Primes.prime d)
    (ho : Γ ⊢[PRAAx] par d ≐ one) (hQ : Γ ⊢[PRAAx] le one Q) (hc : Γ ⊢[PRAAx] gcd Q d ≐ one)
    (hY : Γ ⊢[PRAAx] le (num 4 * ((d * Q) * (d * Q))) Y) :
    let q := d * Q
    let t := quadTwistPar d Q
    let T := (reciprocalCharacter quadTwistP quadTwistM).sum Y (pairT Y (pairT q t))
    Γ ⊢[PRAAx] le (num 3 * fact Y + num 8 * q * T.neg) (num 8 * q * T.pos) :=
  twisted_finite_reciprocal_margin_of_count hp ho hQ hc (twist_period_succ_le hp.andE₁ hQ) hY

end LeanProofs.IPRA.AnalyticNumberTheory.GRH
