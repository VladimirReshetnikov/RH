import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Factorization.ValuationUnitPerturbation
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.VoronoiPairedCoefficients
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.VoronoiPrimitiveMultiplier
import IPRADerivations.DiophantineNumberTheory.Divisibility.SignedScaling

/-! # An obstruction at the first nondividing power of a large prime

Translate by the inverse of p modulo N. In the paired coefficient
identity the leading point mass becomes one and the other term is a
multiple of p. Thus the paired row cannot vanish at precision v_p(X)+1.
No choice of a character is needed. -/

set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 14500

namespace LeanProofs.IPRA.AnalyticNumberTheory.Voronoi

open_ipra
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (coprime_pow_right coprime_mul_right)
open LeanProofs.IPRA.DiophantineNumberTheory.SignedDivisibility (not_dvd_of_scaled)
open LeanProofs.IPRA.IntOrder (zabs)
open ModularArithmetic (inverseResidue)
open NewtonUnitMatrix (twistFactor parityDelta parity_delta_one factor_bounds)
open Primes (prime)
open Valuation (val)
open ValuationCongruence (cutoff cutoff_positive unit_perturbation_not_dvd)

variable {n : ℕ} {Γ : List (Fm PTm n)} {N e v p c m : PTm n}

private theorem delta_unit (hn : Γ ⊢[PRAAx] le (num 3) N) (he : Γ ⊢[PRAAx] le one e)
    (hit : Γ ⊢[PRAAx] rem (p*v) N ≐ one) :
    Γ ⊢[PRAAx] ZT.eq (shiftedDelta N e p v)
      (ZT.ofNat one - ZT.ofNat p * (ZT.ofNat (pw p (pred e)) * parityDelta N e v)) := by
  have mass : Γ ⊢[PRAAx] ZT.eq (parityDelta N e (rem (p*v) N)) (ZT.ofNat one) := by
    ipra_rw [hit] using [NewtonUnitMatrix.subst_parityDelta,ZT.subst_eq]
    exact parity_delta_one e hn
  have pe : Γ ⊢[PRAAx] pw p e ≐ pw p (pred e)*p :=
    (congrAp2 powF (Common.pos_of_one_le he) (.eqRefl p)).eqTrans (pw_succ _ _)
  ipra_lc [shiftedDelta] ZT.toZ_eq mass - ZT.toZ Γ (parityDelta N e v) * natEq pe

private theorem at_inverse (large : Γ ⊢[PRAAx] le (num 6) N) (he : Γ ⊢[PRAAx] le one e)
    (hp : Γ ⊢[PRAAx] le one p) (cop : Γ ⊢[PRAAx] gcd N p ≐ one)
    (hm : Γ ⊢[PRAAx] le one m) (hc : Γ ⊢[PRAAx] rem c N ≐ rem one N)
    (pos : Γ ⊢[PRAAx] le one c) (up : Γ ⊢[PRAAx] gcd c p ≐ one)
    (low : Γ ⊢[PRAAx] gcd c m ≐ one) :
    let v := inverseResidue p N
    Γ ⊢[PRAAx] ZT.eq
      (ZT.ofNat (two * scale N c e) * translate pairedFloors N e one (unitData N (p*m) c e p))
      (ZT.ofNat (two * difference c e * twistFactor N e) *
        (ZT.ofNat one - ZT.ofNat p * (ZT.ofNat (pw p (pred e)) * parityDelta N e v)) +
        ZT.ofNat (p*m) * (ZT.ofNat two * pairedError N m c e p v)) := by
  intro v
  have hn : Γ ⊢[PRAAx] le two N := le_trans (by ipra_le 4) large
  have hi := UnitReflection.inverse_row hn (Gcd.coprime_symm cop)
  have hit : Γ ⊢[PRAAx] rem (p*v) N ≐ one :=
    (rem_of_eq (mul_comm p v)).eqTrans hi.andE₂.andE₂
  have eq := paired_coefficients large he hi.andE₁ hi.andE₂.andE₁ hp cop hm hc pos
    (coprime_mul_right up low) low
  have lhs : Γ ⊢[PRAAx] ZT.eq
      (translate pairedFloors N e one (unitData N (p*m) c e p))
      (translate pairedFloors N e (rem (p*v) N) (unitData N (p*m) c e p)) := by
    ipra_rw [hit] using [subst_translate,ZT.subst_eq]
    exact ZT.derive rfl
  have hd := delta_unit (le_trans (by ipra_le 3) large) he hit
  ipra_zlc [v] 𝔞 (two * scale N c e) * lhs + eq +
    𝔞 (two * difference c e * twistFactor N e) * hd

theorem paired_nonzero (large : Γ ⊢[PRAAx] le (num 6) N) (he : Γ ⊢[PRAAx] le one e)
    (hp : Γ ⊢[PRAAx] prime p) (big : Γ ⊢[PRAAx] lt (N+e+num 3) p) :
    let c := primitiveMultiplier N p
    let m := cutoff p (twistFactor N e)
    Γ ⊢[PRAAx] neg (dvd m (zabs (translate pairedFloors N e one (unitData N m c e p)))) := by
  intro c m
  have hn : Γ ⊢[PRAAx] le one N := le_trans (by ipra_le 5) large
  have pos := le_trans Common.one_le_two hp.andE₁
  have cop := Gcd.coprime_symm (gcd_prime hp
    (Common.not_dvd_of_lt hn (lt_of_le_of_lt (le_trans (le_add_right _ _) (le_add_right _ _)) big)))
  have odd := Gcd.coprime_symm (gcd_prime hp (Common.not_dvd_of_lt Common.one_le_two
    (lt_of_le_of_lt (by ipra_le 𝔞 N + 𝔞 e + 1) big)))
  have spec := primitive_multiplier_spec hn he hp big
  have hc := spec.andE₂.andE₁
  have up := spec.andE₂.andE₂.andE₁
  have hd := Euler.cop_mul hp.andE₁ odd spec.andE₂.andE₂.andE₂.andE₂
  let k := val p (twistFactor N e)
  have eq := at_inverse large he pos cop (pw_one_le pos k) hc (le_trans Common.one_le_two spec.andE₁)
    up (coprime_pow_right up k)
  have cut : Γ ⊢[PRAAx] m ≐ p * pw p k := (pw_succ p k).eqTrans (mul_comm _ _)
  have bad := unit_perturbation_not_dvd
    (ZT.ofNat (pw p (pred e)) * parityDelta N e (inverseResidue p N)) hp.andE₁
    (factor_bounds large he).andE₁ hd
  have hm := cutoff_positive p (twistFactor N e) hp.andE₁
  ipra_rw [cut] using [dvd,rem,subst_ap2,LeanProofs.IPRA.IntOrder.subst_zabs,
    subst_translate,subst_unitData]
  refine not_dvd_of_scaled (cut.eqSymm.eqTrans (hm.eqTrans (congrSucc (congrPred cut)))) eq ?_
  exact .impI (bad.wk.impE ((congrAp2 remF (.eqRefl _) cut.wk).eqTrans .hyp0))

#print axioms paired_nonzero

end LeanProofs.IPRA.AnalyticNumberTheory.Voronoi
