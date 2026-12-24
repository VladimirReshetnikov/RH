import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.VoronoiNormalizedMoments
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.VoronoiOrderMoment

/-! # A nonzero translated floor sum at the valuation cutoff

For p larger than N, every reduced unit s below N is already coprime
to p. Thus a surviving moment yields a surviving order sum at the
same index, without any search in the larger residue interval. -/

set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 15500

namespace LeanProofs.IPRA.AnalyticNumberTheory.Voronoi

open_ipra
open LeanProofs.IPRA.Combinatorics.BinomialLinear (sign)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (coprime_pow_right coprime_mul_right)
open LeanProofs.IPRA.IntOrder (zabs subst_zabs zabs_congr)
open SignedUnitPermutation (supported params subst_params moments moments_at)
open NewtonUnitMatrix (twistFactor)
open Primes (prime)
open Valuation (val)
open ValuationCongruence (cutoff)

variable {n : ℕ} {Γ : List (Fm PTm n)} {s N e p : PTm n}

private theorem survivor (y : ZB) (c e z k : PTm n)
    (hn : Γ ⊢[PRAAx] le two N) (hp : Γ ⊢[PRAAx] prime p)
    (wide : Γ ⊢[PRAAx] lt N p) (hs : Γ ⊢[PRAAx] lt s N)
    (us : Γ ⊢[PRAAx] gcd s N ≐ one) :
    let m := pw p (succ k)
    (Γ ⊢[PRAAx] neg (dvd m (zabs ((moments diffRows y).val s
      (params N (unitData N m c e p) z))))) →
    (Γ ⊢[PRAAx] (gcd s (N*m) ≐ one) ⋏ neg (dvd m (zabs (orderSum y s N m c e p z)))) := by
  intro m bad
  have pos := Common.one_le_of_pos (Euler.pos_of_cop hn us)
  have up := Gcd.coprime_symm (gcd_prime hp (Common.not_dvd_of_lt pos (le_trans hs (le_of_lt wide))))
  have unit := coprime_mul_right us (coprime_pow_right up (succ k))
  have div : Γ ⊢[PRAAx] dvd p m := dvd_of_multiple ((pw_succ _ _).eqTrans (mul_comm _ _))
  have hm : Γ ⊢[PRAAx] le one m := pw_one_le (le_trans Common.one_le_two hp.andE₁) _
  have eq := zabs_congr (ZT.toZ_eq (moments_at (Γ := Γ) diffRows y N (unitData N m c e p) z s))
  refine .andI unit (.impI (bad.wk.impE (dvd_congr eq.wk.eqSymm ?_)))
  exact moment_of_order y c e z hn.wk hm.wk us.wk (.eqRefl _) up.wk div.wk unit.wk .hyp0

def detects (y : ZB) (N m c e p z : PTm n) :=
  Fm.ex (lt (var 0) (Syn.shift N) ⋏ (gcd (var 0) (Syn.shift (N*m)) ≐ one) ⋏
    neg (dvd (Syn.shift m) (zabs (orderSum y (var 0) (Syn.shift N) (Syn.shift m)
      (Syn.shift c) (Syn.shift e) (Syn.shift p) (Syn.shift z)))))
ipra_subst detects [↓Gcd.subst_gcd,dvd,rem,subst_ap2,subst_zabs,subst_orderSum]

theorem detect_of_moment (y : ZB) (c e z k : PTm n)
    (hn : Γ ⊢[PRAAx] le two N) (hp : Γ ⊢[PRAAx] prime p)
    (wide : Γ ⊢[PRAAx] lt N p) :
    let m := pw p (succ k)
    let a := params N (unitData N m c e p) z
    (Γ ⊢[PRAAx] Fm.ex (lt (var 0) (Syn.shift N) ⋏ (gcd (var 0) (Syn.shift N) ≐ one) ⋏
      neg (dvd (Syn.shift m) (zabs ((moments diffRows y).val (var 0) (Syn.shift a)))))) →
    (Γ ⊢[PRAAx] detects y N m c e p z) := by
  intro m a h
  ipra_obtain ⟨hs,us,bad⟩ := h with [hn,hp,wide] using [a,m,subst_detects,
    subst_params,subst_unitData,Fermat.subst_prime,↓Gcd.subst_gcd,pw,subst_ap2]
  unfold detects
  ipra_witness (var 0) using [subst_lt,subst_neg,↓Gcd.subst_gcd,dvd,rem,subst_ap2,↓subst_zabs,subst_orderSum]
  exact .andI hs (survivor y _ _ _ _ hn hp wide hs us bad)

theorem order_detection (y : ZB) (z : PTm n) (support : Γ ⊢[PRAAx] supported y N z)
    (norm : Γ ⊢[PRAAx] ZT.eq (y.val one z) (ZT.ofNat one))
    (parity : Γ ⊢[PRAAx] ZT.eq (y.val (monus N one) z) (-(sign e)))
    (large : Γ ⊢[PRAAx] le (num 6) N) (he : Γ ⊢[PRAAx] le one e)
    (hp : Γ ⊢[PRAAx] prime p) (big : Γ ⊢[PRAAx] lt (N+e+num 3) p) :
    Γ ⊢[PRAAx] detects y N (cutoff p (twistFactor N e)) (primitiveMultiplier N p) e p z :=
  detect_of_moment y _ _ z (val p (twistFactor N e)) (le_trans (by ipra_le 4) large) hp
    (lt_of_le_of_lt (le_trans (le_add_right _ _) (le_add_right _ _)) big)
    (normalized_moment y z support norm parity large he hp big)

#print axioms subst_detects
#print axioms detect_of_moment
#print axioms order_detection

end LeanProofs.IPRA.AnalyticNumberTheory.Voronoi
