import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.VoronoiAdjugate
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.VoronoiMultiplier

/-! # Integral coefficients for all powers of one prime

The adjugate row multiplied by X/|det| depends only on N and e.
For each unit v its translate of the Voronoi floor sum recovers the
two signed point masses times X(c^(e+1)−1), up to an explicit multiple
of 2m. The identity can therefore be evaluated at different levels
with exactly the same coefficients. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 14000

namespace LeanProofs.IPRA.AnalyticNumberTheory.Voronoi

open_ipra
open LeanProofs.IPRA.Analysis.RationalIntegralAdjugate (weight subst_weight)
open NewtonUnitMatrix (action subst_action matrix subst_matrix twistFactor subst_twistFactor
  determinant_dvd_twist parityDelta subst_parityDelta action_beta)
open Primes (prime)
open VoronoiFactors (multiplier multiplier_spec multiplier_power)

variable {n : ℕ} {Γ : List (Fm PTm n)} {N m c e v p : PTm n}

def cofactor (N e : PTm n) := quo (twistFactor N e) (weight (matrix N e) N)
ipra_subst cofactor [quo,subst_ap2,subst_twistFactor,subst_weight,subst_matrix]

def translate (f : ZB) (N e v y : PTm n) := ZT.ofNat (cofactor N e) * action f N e v y
ipra_subst translate [ZT.subst_ofNat,ZT.subst_mul,subst_cofactor,subst_action]

def identity (N m c e v : PTm n) :=
  ZT.eq (ZT.ofNat (two * scale N c e) * translate floors N e v (inputs N m c e))
    (ZT.ofNat (difference c e * twistFactor N e) * parityDelta N e v +
      ZT.ofNat (two*m) * translate errors N e v (inputs N m c e))
ipra_subst identity [ZT.subst_eq,ZT.subst_mul,ZT.subst_add,ZT.subst_ofNat,subst_scale,
  subst_translate,subst_inputs,subst_difference,subst_twistFactor,subst_parityDelta]

theorem coefficients (large : Γ ⊢[PRAAx] le (num 6) N) (he : Γ ⊢[PRAAx] le one e)
    (hv : Γ ⊢[PRAAx] lt v N) (uv : Γ ⊢[PRAAx] gcd v N ≐ one)
    (hm : Γ ⊢[PRAAx] le one m) (hc : Γ ⊢[PRAAx] rem c N ≐ rem one N)
    (pos : Γ ⊢[PRAAx] le one c) (unit : Γ ⊢[PRAAx] gcd c m ≐ one) :
    Γ ⊢[PRAAx] identity N m c e v := by
  have hn : Γ ⊢[PRAAx] le one N := le_trans (by ipra_le 5) large
  have exactFactor : Γ ⊢[PRAAx] twistFactor N e ≐ weight (matrix N e) N * cofactor N e :=
    factor_of_dvd (determinant_dvd_twist large he)
  unfold identity
  ipra_lc [translate] 2 * 𝔞 (cofactor N e) *
      ZT.toZ_eq (action_congruence e v hn hm hc pos unit) +
    𝔞 (cofactor N e) * 𝔞 (difference c e) * ZT.toZ_eq (action_beta large he hv uv) -
    𝔞 (difference c e) * ZT.toZ Γ (parityDelta N e v) * natEq exactFactor

/-- One multiplier for all prime powers, including p⁰. -/
theorem prime_powers (large : Γ ⊢[PRAAx] le (num 6) N) (he : Γ ⊢[PRAAx] le one e)
    (hp : Γ ⊢[PRAAx] prime p) :
    let c := multiplier N p
    Γ ⊢[PRAAx] le two c ⋏ (rem c N ≐ rem one N) ⋏ (gcd c p ≐ one) ⋏
      dvd (VoronoiFactors.A c e) (twistFactor N e) ⋏
      Fm.all (Fm.all (lt (var 0) (Syn.shift (Syn.shift N)) ⟶
        (gcd (var 0) (Syn.shift (Syn.shift N)) ≐ one) ⟶
          identity (Syn.shift (Syn.shift N)) (pw (Syn.shift (Syn.shift p)) (var 1))
            (Syn.shift (Syn.shift c)) (Syn.shift (Syn.shift e)) (var 0))) := by
  have hn : Γ ⊢[PRAAx] le one N := le_trans (by ipra_le 5) large
  have spec := multiplier_spec e hn hp
  refine ipra_and [spec.andE₁, spec.andE₂.andE₁, spec.andE₂.andE₂.andE₁,
    spec.andE₂.andE₂.andE₂, ?_]
  have pos := le_trans Common.one_le_two spec.andE₁
  have hc := spec.andE₂.andE₁
  ipra_enter [hv,uv] with [large,he,hp,pos,hc] using [↓Gcd.subst_gcd,
    VoronoiFactors.subst_multiplier,Fermat.subst_prime,subst_identity,rem,pw,subst_ap2]
  exact coefficients large he hv uv (pw_one_le (le_trans Common.one_le_two hp.andE₁) _)
    hc pos (multiplier_power _ _ hp)

#print axioms subst_cofactor
#print axioms subst_translate
#print axioms subst_identity
#print axioms coefficients
#print axioms prime_powers

end LeanProofs.IPRA.AnalyticNumberTheory.Voronoi
