import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Factorization.ValuationLeadingCoefficient
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.VoronoiCoprimeMoments
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.VoronoiPrimitiveMultiplier
import IPRADerivations.DiophantineNumberTheory.Divisibility.SignedScaling

/-! # A nonzero translated moment at a large prime

A test array y only needs to vanish off the units and to have a unit
value of y(1) − (−1)^e y(−1) modulo p. The lower level term has a
factor p, and so cannot cancel this value at the first power of p
that fails to divide the twist factor. -/

set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 15500

namespace LeanProofs.IPRA.AnalyticNumberTheory.Voronoi

open_ipra
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (coprime_pow_right coprime_mul_right)
open LeanProofs.IPRA.DiophantineNumberTheory.SignedDivisibility (not_dvd_of_scaled)
open LeanProofs.IPRA.IntOrder (zabs subst_zabs)
open SignedUnitPermutation (supported pull params moments)
open NewtonUnitMatrix (twistFactor factor_bounds unit_moment_of_pairing)
open Primes (prime)
open Valuation (val)
open ValuationCongruence (cutoff cutoff_positive leading_not_dvd)

variable {n : ℕ} {Γ : List (Fm PTm n)} {N e p m : PTm n}

private theorem separate {a d : PTm n} {f u v r : ZT n}
    (he : Γ ⊢[PRAAx] le one e)
    (h : Γ ⊢[PRAAx] ZT.eq (ZT.ofNat a * f)
      (ZT.ofNat d * (u - ZT.ofNat (pw p e)*v) + ZT.ofNat (two*m)*r)) :
    Γ ⊢[PRAAx] ZT.eq (ZT.ofNat a * f)
      (ZT.ofNat d * (u - ZT.ofNat p * (ZT.ofNat (pw p (pred e))*v)) +
        ZT.ofNat m * (ZT.ofNat two*r)) := by
  have pe : Γ ⊢[PRAAx] pw p e ≐ pw p (pred e)*p :=
    (congrAp2 powF (Common.pos_of_one_le he) (.eqRefl p)).eqTrans (pw_succ _ _)
  ipra_lc ZT.toZ_eq h - 𝔞 d * ZT.toZ Γ v * natEq pe

theorem pairing_nonzero (y : ZB) (z : PTm n) (support : Γ ⊢[PRAAx] supported y N z)
    (unit : Γ ⊢[PRAAx] gcd (zabs (test y N e z)) p ≐ one)
    (large : Γ ⊢[PRAAx] le (num 6) N) (he : Γ ⊢[PRAAx] le one e)
    (hp : Γ ⊢[PRAAx] prime p) (big : Γ ⊢[PRAAx] lt (N+e+num 3) p) :
    let c := primitiveMultiplier N p
    let m := cutoff p (twistFactor N e)
    Γ ⊢[PRAAx] neg (dvd m (zabs (floorPairing y N m c e p z))) := by
  intro c m
  have hn : Γ ⊢[PRAAx] le one N := le_trans (by ipra_le 5) large
  have pos := le_trans Common.one_le_two hp.andE₁
  have cop := Gcd.coprime_symm (gcd_prime hp
    (Common.not_dvd_of_lt hn (lt_of_le_of_lt (le_trans (le_add_right _ _) (le_add_right _ _)) big)))
  have odd := Gcd.coprime_symm (gcd_prime hp (Common.not_dvd_of_lt Common.one_le_two
    (lt_of_le_of_lt (by ipra_le 𝔞 N + 𝔞 e + 1) big)))
  have spec := primitive_multiplier_spec hn he hp big
  have up := spec.andE₂.andE₂.andE₁
  have hd := Euler.cop_mul hp.andE₁ odd spec.andE₂.andE₂.andE₂.andE₂
  let k := val p (twistFactor N e)
  have low := coprime_pow_right up k
  have eq := separate he (coprime_pairing y z support large he pos cop (pw_one_le pos k)
    spec.andE₂.andE₁ (le_trans Common.one_le_two spec.andE₁) (coprime_mul_right up low) low)
  have cut : Γ ⊢[PRAAx] m ≐ p * pw p k := (pw_succ p k).eqTrans (mul_comm _ _)
  have bad := leading_not_dvd
    (ZT.ofNat (pw p (pred e)) * test (pull y) N e (params N p z)) hp.andE₁
    (factor_bounds large he).andE₁ hd unit
  have hm := cutoff_positive p (twistFactor N e) hp.andE₁
  ipra_rw [cut] using [dvd,rem,subst_ap2,subst_zabs,subst_floorPairing]
  refine not_dvd_of_scaled (cut.eqSymm.eqTrans (hm.eqTrans (congrSucc (congrPred cut)))) eq ?_
  exact .impI (bad.wk.impE ((congrAp2 remF (.eqRefl _) cut.wk).eqTrans .hyp0))

theorem unit_moment (y : ZB) (z : PTm n) (support : Γ ⊢[PRAAx] supported y N z)
    (unit : Γ ⊢[PRAAx] gcd (zabs (test y N e z)) p ≐ one)
    (large : Γ ⊢[PRAAx] le (num 6) N) (he : Γ ⊢[PRAAx] le one e)
    (hp : Γ ⊢[PRAAx] prime p) (big : Γ ⊢[PRAAx] lt (N+e+num 3) p) :
    let c := primitiveMultiplier N p
    let m := cutoff p (twistFactor N e)
    let a := params N (unitData N m c e p) z
    Γ ⊢[PRAAx] Fm.ex (lt (var 0) (Syn.shift N) ⋏ (gcd (var 0) (Syn.shift N) ≐ one) ⋏
      neg (dvd (Syn.shift m) (zabs ((moments diffRows y).val (var 0) (Syn.shift a))))) := by
  intro c m a
  have hm : Γ ⊢[PRAAx] le one m := pw_one_le (le_trans Common.one_le_two hp.andE₁) _
  exact unit_moment_of_pairing diffRows y N e (unitData N m c e p) z hm
    (pairing_nonzero y z support unit large he hp big)

#print axioms pairing_nonzero
#print axioms unit_moment

end LeanProofs.IPRA.AnalyticNumberTheory.Voronoi
