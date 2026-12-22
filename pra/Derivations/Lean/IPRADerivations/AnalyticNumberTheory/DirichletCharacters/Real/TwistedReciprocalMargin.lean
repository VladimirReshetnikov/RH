import IPRADerivations.Foundations.BoundedSumSearch
import IPRADerivations.AnalyticNumberTheory.DirichletCharacters.Real.QuadraticSmoothingReciprocal
import IPRADerivations.AnalyticNumberTheory.DirichletCharacters.QuadraticCharacterWindows

/-!
# Finite reciprocal sums for a quadratic character times a principal character

For an odd prime `d` and a positive coprime modulus `Q`, the product
has `B = ⌊d/2⌋ · φ(Q)` residues of each sign per period. For any `L > B`,
the finite reciprocal sum is at least `3/(8L)` through each cutoff `Y ≥ 4L²`.

A separate bounded search exhibits a negative unit. Its negative value
forces both factors in the product to be nonzero, so the residue is
coprime to both `d` and `Q`.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open_ipra exports
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.Foundations.BoundedReflection (wit wit_of_sum_ne_zero)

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
  have hd := prime_eq_succ_pred hp
  have hQ' := Common.pos_of_one_le hQ
  have pos : Γ ⊢[PRAAx] le one (ap2 (sumF quadTwistM) q t) :=
    le_congr (twist_oneP hp hQ) (twist_mean hp ho hQ hc)
      (sum_term_le quadTwistP (Multiplicative.rem_lt' (Common.pos_mul hd hQ') one))
  have found := wit_of_sum_ne_zero quadTwistM (OrderTactics.ne_zero_of_one_le pos)
  have hu : Γ ⊢[PRAAx] lt u q := found.andE₁
  have bits : Γ ⊢[PRAAx] le (inst2 quadTwistP u t + inst2 quadTwistM u t) one := by
    ipra_elim (twist_bound hp hQ) at u with [hu] using [subst_inst2]
  have hm : Γ ⊢[PRAAx] le one (inst2 quadTwistM u t) := OrderTactics.one_le_of_ne_zero found.andE₂
  have minusOne := le_antisymm (le_trans (le_add_left _ _) bits) hm
  have plusZero : Γ ⊢[PRAAx] inst2 quadTwistP u t ≐ zero :=
    le_antisymm (by ipra_le sl bits + sl hm) (zero_le _)
  have unit : Γ ⊢[PRAAx] gcd u q ≐ one := by
    have row := le_congr (.eqRefl _) (rcc_twist_readM u d Q) hm
    rw [inst2_quadM, inst2_prinP] at row
    refine Multiplicative.cop_both hd hQ'
      ((Multiplicative.gcd_rem hd u).eqSymm.eqTrans ?_)
      ((Multiplicative.gcd_rem hQ' u).eqSymm.eqTrans ?_)
    all_goals
      refine Common.eq_of_eqb (le_antisymm (Common.eqb_le_one _ _) ?_)
      ipra_pos with [row]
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
