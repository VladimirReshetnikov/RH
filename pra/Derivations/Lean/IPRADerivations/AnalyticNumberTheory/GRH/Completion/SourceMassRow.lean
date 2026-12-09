import IPRADerivations.AnalyticNumberTheory.GRH.Completion.DecayGridMass
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.Order
import IPRADerivations.DiophantineNumberTheory.Coprime
import IPRADerivations.Foundations.PowerTactics

/-!
# A prime-free row of the twisted source: the power `d^{φ(q)}` of the twist

The row weight of a twisted source at the index `r` is
`twistedResidue(d, q, r)·Λ_w(r)`, with

  `twistedResidue(d, q, r) = [r ≡ 1 (q)]·(1 − [gcd(r, d) = 1]·[r is a square mod d]
                                           + [gcd(r, d) = 1]·[r is not a square mod d])`.

A prime `p ≡ 1 (q)` with `(p|d) = −1` would give a row of weight `2·w(p)`, but no such supply (primes in
a progression with a prescribed Legendre symbol) is available. This module uses instead the prime power
`r = d^{φ(q)}` of the twist itself, which needs no distribution of primes:

* `r ≡ 1 (q)` by Euler's theorem (`Euler.euler_at`, since `gcd(d, q) = 1`);
* `gcd(r, d) = d ≠ 1`, so both quadratic bits vanish and `twistedResidue(d, q, r) = 1`;
* `Λ_w(d^{φ(q)}) = w(d)` (`PrimePowerMangoldt.lam_pw'`, as `φ(q) ≥ 1`), and `w(d) ≥ 1`.

Results:

* `gcd_power_ramified`: `[gcd(d^k, d) = 1] = 0` for `d ≥ 2`, `k ≥ 1`.
* `twisted_residue_power`: `twistedResidue(d, q, d^{φ(q)}) = 1` for `q ≥ 1`, `d` prime, `gcd(q, d) = 1`.
* `wt_positive`: `w(p) = S(pM, F) − S(M, F) ≥ ⌊F/(M+1)⌋ ≥ 1` for `p ≥ 2`, `1 ≤ M`, `M + 1 ≤ F`.
* `lam_power`: `Λ_w(d^{φ(q)}) = w(d)`.
* `row_weight_power`: `1 ≤ twistedResidue(d, q, d^{φ(q)})·Λ_w(d^{φ(q)})` at the mesh `M ≥ 1` and the
  horizon `Hz ≥ M + 1` (weight read at `(M, Hz!)`).

Not proved here: nothing is assumed beyond the displayed hypotheses. In particular nothing is said about
rows `r < d`: a row of nonzero weight coprime to `d` needs a prime power `≡ 1 (q)` that is a non-residue
modulo `d`, a statement about primes in progressions with a prescribed Legendre symbol.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceMassRow

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.AnalyticNumberTheory.Harmonic (S)
open LeanProofs.IPRA.AnalyticNumberTheory.HarmonicChebyshev (wt wt_at S_mono)
open LeanProofs.IPRA.AnalyticNumberTheory.WeightedMangoldt (Lam)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_of_eq' gcd_greatest' dvd_self' eq_one_of_dvd_one
  gcd_comm_one)
open PrimeRemainderHarmonicBound (twistedResidue)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- A prime is at least two. -/
theorem two_le_prime {d : PTm n} (hd : Γ ⊢[PRAAx] Primes.prime d) : Γ ⊢[PRAAx] le two d := by
  have h := hd; unfold Primes.prime at h; exact Prf.andE₁ h

/-- `[gcd(d^k, d) = 1] = 0` for `d ≥ 2` and `k ≥ 1`: the power is ramified at the twist. -/
theorem gcd_power_ramified {d k : PTm n} (h2 : Γ ⊢[PRAAx] le two d) (hk : Γ ⊢[PRAAx] le one k) :
    Γ ⊢[PRAAx] eqb (gcd (pw d k) d) one ≐ zero := by
  have hp : Γ ⊢[PRAAx] d ≐ succ (pred d) := Common.pos_of_two_le h2
  have hk' : Γ ⊢[PRAAx] k ≐ succ (pred k) := Common.pos_of_one_le hk
  have e : Γ ⊢[PRAAx] pw d k ≐ d*pw d (pred k) :=
    (congrAp2 powF hk' (.eqRefl d)).eqTrans ((pw_succ d (pred k)).eqTrans (mul_comm _ _))
  have g : Γ ⊢[PRAAx] dvd d (gcd (pw d k) d) := gcd_greatest' hp (dvd_of_eq' hp e) (dvd_self' hp)
  refine eqb_of_ne (.impI ?_)
  have d1 := eq_one_of_dvd_one hp.wk (dvd_congr Prf.hyp0 g.wk)
  exact lt_irrefl one _ (le_congr (.eqRefl _) d1 h2.wk)

/-- `φ(q) ≥ 1` for `q ≥ 1`. -/
theorem phi_positive {q : PTm n} (hq : Γ ⊢[PRAAx] le one q) : Γ ⊢[PRAAx] le one (phi q) :=
  Common.one_le_of_pos (LeanProofs.IPRA.AnalyticNumberTheory.Order.phi_pos (Common.pos_of_one_le hq))

/-- **The twisted weight of `d^{φ(q)}` is one.** -/
theorem twisted_residue_power {d q : PTm n} (hq : Γ ⊢[PRAAx] le one q) (hd : Γ ⊢[PRAAx] Primes.prime d)
    (hc : Γ ⊢[PRAAx] gcd q d ≐ one) :
    Γ ⊢[PRAAx] twistedResidue d q (pw d (phi q)) ≐ one := by
  let r := pw d (phi q)
  have h2 := two_le_prime hd
  have hdq : Γ ⊢[PRAAx] gcd d q ≐ one := gcd_comm_one (Common.pos_of_two_le h2) hc
  have r1 : Γ ⊢[PRAAx] eqb (rem r q) (rem one q) ≐ one :=
    eqb_of_eq (Euler.euler_at hdq (Common.pos_of_one_le hq))
  have g0 : Γ ⊢[PRAAx] eqb (gcd r d) (succ zero) ≐ zero := gcd_power_ramified h2 (phi_positive hq)
  show Γ ⊢[PRAAx] eqb (rem r q) (rem one q)*(monus one (inst2 quadP r d)+inst2 quadM r d) ≐ one
  rw [inst2_quadP, inst2_quadM]
  exact (congrMul r1 (congrAdd (congrMonus (.eqRefl one) (mul_eq_zero_of_left g0)) (mul_eq_zero_of_left g0))).eqTrans
    ((congrMul (.eqRefl one) (congrAdd (monus_zero one) (.eqRefl zero))).eqTrans (by ipra_ring))

/-- `w(p) = S(pM, F) − S(M, F) ≥ 1` for `p ≥ 2`, `1 ≤ M` and `M + 1 ≤ F`. -/
theorem wt_positive (p M F : PTm n) (hp : Γ ⊢[PRAAx] le two p) (hM : Γ ⊢[PRAAx] le one M)
    (hF : Γ ⊢[PRAAx] le (succ M) F) :
    Γ ⊢[PRAAx] le one (inst2 wt p (pairT M F)) := by
  have h0 : Γ ⊢[PRAAx] le (M*two) (M*p) := mul_le_mul_left M hp
  have h1 : Γ ⊢[PRAAx] le (succ M) (M*p) := by ipra_le! with [hM, h0]
  have h2 : Γ ⊢[PRAAx] le (S (succ M) F) (S (M*p) F) := S_mono F h1
  have h3 : Γ ⊢[PRAAx] S (succ M) F ≐ S M F+quo F (succ M) := Harmonic.S_at_succ M F
  have h4 : Γ ⊢[PRAAx] le one (quo F (succ M)) :=
    Division.le_quo_of_mul_le (.eqRefl _) (le_congr (Common.mul_one_right _).eqSymm (.eqRefl _) hF)
  have e6 : Γ ⊢[PRAAx] S (M*p) F ≐ S M F+monus (S (M*p) F) (S M F) :=
    eq_add_of_le (S_mono F (le_trans (le_succ_self M) h1))
  have h : Γ ⊢[PRAAx] le one (monus (S (M*p) F) (S M F)) := by ipra_le! with [h2, h3, h4, e6]
  exact le_congr (.eqRefl _) (wt_at p M F).eqSymm h

/-- `Λ_w(d^{φ(q)}) = w(d)`. -/
theorem lam_power {d q : PTm n} (hq : Γ ⊢[PRAAx] le one q) (hd : Γ ⊢[PRAAx] Primes.prime d) (y : PTm n) :
    Γ ⊢[PRAAx] Lam wt (pw d (phi q)) y ≐ inst2 wt d y :=
  PrimePowerMangoldt.lam_pw' wt hd (Common.pos_of_one_le (phi_positive hq)) y

/-- **The row `d^{φ(q)}` has weight at least one**, read at the mesh `M ≥ 1` and the horizon
`Hz ≥ M + 1`. -/
theorem row_weight_power {d q : PTm n} (M Hz : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hd : Γ ⊢[PRAAx] Primes.prime d) (hc : Γ ⊢[PRAAx] gcd q d ≐ one)
    (hM : Γ ⊢[PRAAx] le one M) (hHz : Γ ⊢[PRAAx] le (succ M) Hz) :
    Γ ⊢[PRAAx] le one (twistedResidue d q (pw d (phi q))*Lam wt (pw d (phi q)) (pairT M (fact Hz))) :=
  Common.one_le_mul _ _ (le_congr (.eqRefl _) (twisted_residue_power hq hd hc).eqSymm (le_refl one))
    (le_congr (.eqRefl _) (lam_power hq hd _).eqSymm
      (wt_positive d M (fact Hz) (two_le_prime hd) hM (le_trans hHz (PsiModulus.le_fact Hz))))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceMassRow
