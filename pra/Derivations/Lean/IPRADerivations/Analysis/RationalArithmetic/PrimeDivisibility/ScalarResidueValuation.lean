import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.ScalarResidue
import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.ValuationBounds
import IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalPrimeSumFloor
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.ScaledDivisibility
import IPRADerivations.DiophantineNumberTheory.Divisibility.Signed
import IPRADerivations.Core.BinderTactics

/-! # Recovering Rational Prime Valuations from Modular Scalar Residues

For any prime `p`, precision `k`, exponent `s ≤ k`, and `p`-integral rational code `t`,
`p^s` divides `scalarResidue p k t` if and only if `p^s` divides `zabs (numeratorOf t)`.
Apply this test to the integral multiple `p^δ y` to read a lower bound `s - δ`
or an exact valuation `r - δ` when the residue has order `r < k`.
The clearing exponent `δ` and the precision `k` are independent.
In particular, a zero residue at precision `s + δ` certifies a floor of `s` for `y`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Analysis.RationalPrimeDivisibility

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory
open Primes (prime)
open Valuation (val)
open RationalSupMetric (numeratorOf denominatorOf)
open RationalArithmetic (multiply)
open RationalDeterminantPrimeIntegral (integral denominator_valuation_zero)
open RationalPrimeValuation (nonzero value val_prime_power subst_nonzero subst_value)
open RationalPrimeSumFloor (atLeast)
open GaussianRationalSyntheticBounds (natCode)
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open LeanProofs.IPRA.DiophantineNumberTheory.SignedDivisibility (dvd_zabs_iff_of_dvd_sub)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- For any prime `p`, exponent `s ≤ k`, and `p`-integral rational `t`, `p^s` divides
`scalarResidue p k t` if and only if `p^s` divides `zabs (numeratorOf t)`. -/
theorem scalar_residue_dvd_iff (p k s t : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hsk : Γ ⊢[PRAAx] le s k) (ht : Γ ⊢[PRAAx] integral p t) :
    Γ ⊢[PRAAx] Fm.iff (dvd (pw p s) (scalarResidue p k t)) (dvd (pw p s) (zabs (numeratorOf t))) := by
  have pos := Common.pos_of_two_le hp.andE₁
  have hm := Common.pos_pw pos s
  have hq := Common.pos_pw pos k
  have div := Common.pw_dvd_of_le p hsk
  have unit := ModularArithmetic.dvd_unit_residue_iff (residue (pw p k) t) hm hq div
    (denominator_inverse p k t hp ht)
  have diff := pair_difference_multiple (pw p k) (fstT t) (Common.one_le_of_pos hq)
  have num := dvd_zabs_iff_of_dvd_sub hm (dvd_trans_all div diff)
  exact .andI (.impI (num.andE₁.wk.impE (unit.andE₁.wk.impE Prf.hyp0)))
    (.impI (unit.andE₂.wk.impE (num.andE₂.wk.impE Prf.hyp0)))

/-- Exact nonnegative valuation of a `p`-integral rational `t` from exact `p^r`-divisibility
of `scalarResidue p k t` with `r < k`. -/
theorem integral_value_of_scalar_residue (p k r t : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hrk : Γ ⊢[PRAAx] lt r k) (ht : Γ ⊢[PRAAx] integral p t)
    (hdvd : Γ ⊢[PRAAx] dvd (pw p r) (scalarResidue p k t))
    (hndvd : Γ ⊢[PRAAx] neg (dvd (pw p (succ r)) (scalarResidue p k t))) :
    Γ ⊢[PRAAx] nonzero t ⋏ ZT.eq (value p t) (ZT.ofNat r) := by
  let X := zabs (numeratorOf t)
  have hdr : Γ ⊢[PRAAx] dvd (pw p r) X :=
    (scalar_residue_dvd_iff p k r t hp (le_of_lt hrk) ht).andE₁.impE hdvd
  have hndr : Γ ⊢[PRAAx] neg (dvd (pw p (succ r)) X) :=
    .impI (hndvd.wk.impE ((scalar_residue_dvd_iff p k (succ r) t hp hrk ht).andE₂.wk.impE Prf.hyp0))
  have exactVal := Valuation.exact_of_dvd_not_dvd hp.andE₁ hdr hndr
  have hvden : Γ ⊢[PRAAx] val p (denominatorOf t) ≐ zero := denominator_valuation_zero p t hp ht
  have heq : Γ ⊢[PRAAx] ZT.eq (value p t) (ZT.ofNat r) :=
    (congrAdd exactVal.andE₂ (.eqRefl zero)).eqTrans (congrAdd (.eqRefl r) hvden.eqSymm)
  exact .andI (Common.one_le_of_pos exactVal.andE₁) heq

/-- Exact signed valuation `⟨r, δ⟩` (`r - δ`) of any rational `y` whose cleared multiple
`natCode (p^δ) * y` is `p`-integral and has `scalarResidue p k` divisible by `p^r` but not `p^(r + 1)`. -/
theorem cleared_value_of_scalar_residue (p k r y : PTm n) {δ : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hrk : Γ ⊢[PRAAx] lt r k)
    (hint : Γ ⊢[PRAAx] integral p (multiply (natCode (pw p δ)) y))
    (hdvd : Γ ⊢[PRAAx] dvd (pw p r) (scalarResidue p k (multiply (natCode (pw p δ)) y)))
    (hndvd : Γ ⊢[PRAAx] neg (dvd (pw p (succ r)) (scalarResidue p k (multiply (natCode (pw p δ)) y)))) :
    Γ ⊢[PRAAx] nonzero y ⋏ ZT.eq (value p y) (⟨r, δ⟩ : ZT n) := by
  let t := multiply (natCode (pw p δ)) y
  have ht := integral_value_of_scalar_residue p k r t hp hrk hint hdvd hndvd
  have hny : Γ ⊢[PRAAx] nonzero y := (RationalPrimeFactors.factors _ _ ht.andE₁).andE₂
  have hq1 := pw_one_le (le_trans Common.one_le_two hp.andE₁) δ
  have hmul := natural_multiple_value p (pw p δ) y hp hq1 hny
  have hvδ := val_prime_power p δ hp
  refine .andI hny ?_
  ipra_lc [t] ZT.toZ_eq ht.andE₂ - ZT.toZ_eq hmul.andE₂ - natEq hvδ

/-- Lower valuation bound `atLeast p ⟨s, δ⟩ y` (`nonzero y → s - δ ≤ value p y`) whenever
`natCode (p^δ) * y` is `p`-integral and `p^s` divides its `scalarResidue` (`s ≤ k`). -/
theorem cleared_atLeast_of_scalar_residue (p k s y : PTm n) {δ : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hsk : Γ ⊢[PRAAx] le s k)
    (hint : Γ ⊢[PRAAx] integral p (multiply (natCode (pw p δ)) y))
    (hdvd : Γ ⊢[PRAAx] dvd (pw p s) (scalarResidue p k (multiply (natCode (pw p δ)) y))) :
    Γ ⊢[PRAAx] atLeast p (⟨s, δ⟩ : ZT n) y := by
  unfold atLeast
  ipra_enter [hny] with [hp, hsk, hint, hdvd] using [subst_nonzero, subst_value]
  let Δy : List (Fm PTm n) := nonzero y :: Γ
  let t := multiply (natCode (pw p δ)) y
  have hq1 := pw_one_le (le_trans Common.one_le_two hp.andE₁) δ
  have hmul := natural_multiple_value p (pw p δ) y hp hq1 hny
  have hvδ := val_prime_power p δ hp
  have hX_pos := Common.pos_of_one_le hmul.andE₁
  have hds : Δy ⊢[PRAAx] dvd (pw p s) (zabs (numeratorOf t)) :=
    (scalar_residue_dvd_iff p k s t hp hsk hint).andE₁.impE hdvd
  have hsv := Valuation.exponent_le_of_dvd hp.andE₁ hX_pos hds
  have hvden : Δy ⊢[PRAAx] val p (denominatorOf t) ≐ zero := denominator_valuation_zero p t hp hint
  ipra_zle [value, t] sl hsv with
    -ZT.toZ_eq hmul.andE₂ - natEq hvδ - natEq hvden

/-- A zero residue certifies any natural valuation floor covered by the precision
after paying the denominator exponent. -/
theorem cleared_atLeast_of_zero_scalar_residue (p k s y : PTm n) {δ : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hsk : Γ ⊢[PRAAx] le (s + δ) k)
    (hint : Γ ⊢[PRAAx] integral p (multiply (natCode (pw p δ)) y))
    (hz : Γ ⊢[PRAAx] scalarResidue p k (multiply (natCode (pw p δ)) y) ≐ zero) :
    Γ ⊢[PRAAx] atLeast p (ZT.ofNat s) y := by
  have h := cleared_atLeast_of_scalar_residue p k k y hp (le_refl k) hint
    (dvd_congr hz.eqSymm (rem_zero _))
  unfold atLeast at h ⊢
  ipra_enter [hy] with [h,hsk] using [subst_nonzero,subst_value]
  ipra_zle zsl (h.impE hy) + sl hsk

end LeanProofs.IPRA.Analysis.RationalPrimeDivisibility
