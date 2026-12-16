import IPRADerivations.Algebra.FiniteSeries.TranslatedSpeed
import IPRADerivations.Algebra.DividedPowers.SepticZeta
import IPRADerivations.Algebra.PolynomialWords.QuadraticIrreducible
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.NonzeroResidue
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Factorization.ExponentialScales

/-! # The coefficient extension and the speed of the inert case, at every inert prime

For an odd prime `p`, a scalar `b` nonzero modulo `p` and `δ` with
`x² + δ` rootless modulo `p`, the inert criteria work over the weighted packet
of degree `inertDegree p` modulo `q = p^(2d)` with the unit `u = (q−1)·b⁻¹`.
They ask for a coefficient extension with a split forward map and a linear
retraction, and for a normalized speed `α` in it with `α² = −δ`
(`TerminalNullCouplingThetaInertGenerator.inert_generator_tests`, hypotheses
`data`, `hα`, `sqα`). `translated_inert_data` supplies these four statements,
in the literal form of those hypotheses, for the translated extension
`X = Y² + δ` and the speed `translatedSpeed`: the split maps are
`translation_split_linear`, and the speed is `translated_speed_prime`, whose
arithmetic inputs are derived here from the prime, its parity and the
rootless quadratic. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.Cleared

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra.FiniteSeries.MonicCoefficients
open LeanProofs.IPRA.Algebra.PolynomialWords (noRoot noRoot_not_dvd weightedRoot)
open LeanProofs.IPRA.AnalyticNumberTheory
open Primes (prime)
open ModularArithmetic (primePowerInverse prime_power_inverse not_dvd_of_lt)
open ExponentialScales (inertDegree)
open LeanProofs.IPRA.DiophantineNumberTheory.ModularCertificate (rem_mul_congr2)
open Coefficients

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- `(q−1)·j` and `(q−1)·b` are inverse modulo `q` when `j` and `b` are. -/
theorem weighted_unit_inverse (q j b : PTm n) (hq : Γ ⊢[PRAAx] le two q)
    (hjb : Γ ⊢[PRAAx] rem (j * b) q ≐ one) :
    Γ ⊢[PRAAx] rem ((pred q * j) * (pred q * b)) q ≐ one := by
  have pos := le_trans Common.one_le_two hq
  have hM := Common.pos_of_one_le pos
  have e : Γ ⊢[PRAAx] (pred q * j) * (pred q * b) ≐ (pred q * pred q) * (j * b) := by ipra_ring
  refine (congrAp2 remF e (.eqRefl _)).eqTrans ?_
  refine (rem_mul_congr2 hM ((pred_square_rem q hq).eqTrans (Euler.rem_small hq hq).eqSymm)
    (hjb.eqTrans (Euler.rem_small hq hq).eqSymm)).eqTrans ?_
  exact (congrAp2 remF (one_mul _) (.eqRefl _)).eqTrans (Euler.rem_small hq hq)

/-- Two is nonzero modulo an odd number that is at least two. -/
theorem two_nonzero_of_odd (p : PTm n) (h2 : Γ ⊢[PRAAx] le two p)
    (odd : Γ ⊢[PRAAx] rem p two ≐ one) :
    Γ ⊢[PRAAx] neg (rem two p ≐ zero) := by
  refine .orE (lt_or_eq_of_le h2) (not_dvd_of_lt Common.one_le_two Prf.hyp0) ?_
  have hM : (two ≐ p) :: Γ ⊢[PRAAx] (two : PTm n) ≐ succ (pred two) :=
    Common.pos_of_one_le Common.one_le_two
  have rr : (two ≐ p) :: Γ ⊢[PRAAx] rem (two * one + zero) two ≐ zero :=
    (div_mod_unique_at (x := two * one + zero) (q := one) (r := zero) hM (.eqRefl _)
      (le_trans Common.one_le_two (le_refl two))).andE₂
  have e : (two ≐ p) :: Γ ⊢[PRAAx] rem p two ≐ zero :=
    (congrAp2 remF (Prf.hyp0.eqSymm.eqTrans (by ipra_ring)) (.eqRefl two)).eqTrans rr
  exact succ_ne_zero' _ (a := zero) (odd.wk.eqSymm.eqTrans e)

/-- The inert degree is at least two. -/
theorem inert_degree_two (p : PTm n) (h2 : Γ ⊢[PRAAx] le two p) :
    Γ ⊢[PRAAx] le two (inertDegree p) := by
  have hp2 : Γ ⊢[PRAAx] p ≐ succ (succ (monus p two)) := (eq_add_of_le h2).eqTrans (by ipra_ring)
  have m1 : Γ ⊢[PRAAx] monus p one ≐ succ (monus p two) :=
    (congrMonus hp2 (.eqRefl one)).eqTrans ((succ_monus_succ _ _).eqTrans (monus_zero _))
  have e : Γ ⊢[PRAAx] inertDegree p ≐
      two + (monus p two * monus p two + num 4 * monus p two + one) := by
    unfold inertDegree
    refine (congrMul m1 (congrAdd hp2 (.eqRefl one))).eqTrans ?_
    apply deriveNat; ipra_simps; ring
  exact le_congr (.eqRefl two) e.eqSymm (le_add_right two _)

variable [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]

/-- The split extension and the speed of the inert tests, for every odd prime with `x² + δ` rootless. -/
theorem translated_inert_data (p d S s b δ : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hd : Γ ⊢[PRAAx] le one d)
    (odd : Γ ⊢[PRAAx] rem p two ≐ one)
    (hb : Γ ⊢[PRAAx] neg (rem b p ≐ zero))
    (miss : Γ ⊢[PRAAx] noRoot p δ) :
    let q := pw p (d+d)
    let j := primePowerInverse p (d+d) b
    let D := inertDegree p
    let u := pred q * j
    let R := weightedRoot q p u
    let J := two * D
    let r := translatedRelation q p D u δ
    let x := translationEmbeddingData q p D s u δ
    let y := translatedData q D R S δ
    let α := translatedSpeed p (d+d) D s u δ (primePowerInverse p one δ) (primePowerInverse p one two)
    Γ ⊢[PRAAx] splitCoeffMap packedEvalBody evenRetraction q D R S J r s x y ⋏
      coeffLinear packedEvalBody evenRetraction q D R S J r s x y ⋏
      coeffMul q J r s (coeffUnit q J r s) α ≐ α ⋏
      coeffMul q J r s α α ≐ coeffScale q J (pred q) (coeffScalar q J r s δ) := by
  intro q j D u R J r x y α
  have h2 := hp.andE₁
  have hk : Γ ⊢[PRAAx] le one (d+d) := le_trans hd (le_add_right d d)
  have hq : Γ ⊢[PRAAx] le two q := le_trans h2 (le_base_pw hk)
  have hD2 : Γ ⊢[PRAAx] le two D := inert_degree_two p h2
  have hD1 := le_trans Common.one_le_two hD2
  have split := translation_split_linear q p D S u δ s hq hD2
  have huv : Γ ⊢[PRAAx] rem (u * (pred q * b)) q ≐ one :=
    weighted_unit_inverse q j b hq (prime_power_inverse p (d+d) b hp hk hb)
  obtain ⟨_, speed⟩ := translated_speed_prime p (d+d) D s u (pred q * b) δ hp hk hD1 huv
    (two_nonzero_of_odd p h2 odd) (noRoot_not_dvd (le_trans Common.one_le_two h2) miss)
  exact .andI split.andE₁ (.andI split.andE₂ (.andI speed.andE₁ speed.andE₂.andE₁))

#print axioms weighted_unit_inverse
#print axioms two_nonzero_of_odd
#print axioms inert_degree_two
#print axioms translated_inert_data

end LeanProofs.IPRA.Algebra.DividedPowers.Cleared
