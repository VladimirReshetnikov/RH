import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.QuadraticCharacter

/-!
# The quadratic twist on a progression

The factor `[j ≡ 1 (mod q)] · (1 − χ_d(j))` is at most two.
On a nonunit modulo `d` both character bits vanish, so only the
progression test remains. For a prime `d` coprime to `q ≥ 1`, the
power `j = d^φ(q)` passes this test by Euler's theorem. Its Mangoldt
weight is the harmonic weight at `d`, which is positive as soon as
the first summand beyond the mesh is covered.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderHarmonicBound

open_ipra
variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The factor `1-χ_d(j)` on the residue class of one modulo `q`.
The two natural character columns are the existing quadratic encoding. -/
def twistedResidue (d q j : PTm n) : PTm n :=
  eqb (rem j q) (rem one q) * (monus one (inst2 quadP j d)+inst2 quadM j d)

/-- The restriction to one residue class preserves the quadratic twist bound. -/
theorem twisted_residue_le_two (d q j : PTm n) :
    Γ ⊢[PRAAx] le (twistedResidue d q j) two := by
  have neg : Γ ⊢[PRAAx] le (inst2 quadM j d) one :=
    le_trans (le_add_left _ _) (le_congr (qc_quad_split j d).eqSymm (.eqRefl one)
      (Common.eqb_le_one (gcd j d) one))
  have bound := Common.mul_le_mul (Common.eqb_le_one (rem j q) (rem one q))
    (add_le_add₂ (Common.monus_le_self one (inst2 quadP j d)) neg)
  exact le_congr (.eqRefl _) (by ipra_ring) bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderHarmonicBound

namespace LeanProofs.IPRA.AnalyticNumberTheory.TwistedResidue

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.AnalyticNumberTheory.HarmonicChebyshev (wt)
open LeanProofs.IPRA.AnalyticNumberTheory.WeightedMangoldt (Lam)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH (qc_quad_split)
export LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderHarmonicBound
  (twistedResidue twisted_residue_le_two)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- At any nonunit the twist reduces to the progression indicator. -/
theorem twisted_residue_of_nonunit {d j : PTm n} (q : PTm n)
    (h : Γ ⊢[PRAAx] eqb (gcd j d) one ≐ zero) :
    Γ ⊢[PRAAx] twistedResidue d q j ≐ eqb (rem j q) (rem one q) := by
  have bits := (qc_quad_split (Γ := Γ) j d).eqTrans h
  unfold twistedResidue
  ipra_rw [Common.monus_one_of_zero (Common.add_eq_zero_left bits), Common.add_eq_zero_right bits,
    add_zero, Common.mul_one_right] using [subst_inst2, subst_eqb, rem]

/-- **The twisted weight of `d^{φ(q)}` is one.** -/
theorem twisted_residue_power {d q : PTm n} (hq : Γ ⊢[PRAAx] le one q) (hd : Γ ⊢[PRAAx] Primes.prime d)
    (hc : Γ ⊢[PRAAx] gcd q d ≐ one) :
    Γ ⊢[PRAAx] twistedResidue d q (pw d (phi q)) ≐ one :=
  (twisted_residue_of_nonunit q (Totient.eqb_gcd_pw_self hd.andE₁
    (AnalyticNumberTheory.Order.phi_positive hq))).eqTrans
    (eqb_of_eq (Euler.euler_at (Gcd.coprime_symm hc) (Common.pos_of_one_le hq)))

/-- **The row `d^{φ(q)}` has weight at least one**, read at the mesh `M ≥ 1` and the horizon
`Hz ≥ M + 1`. -/
theorem row_weight_power {d q : PTm n} (M Hz : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hd : Γ ⊢[PRAAx] Primes.prime d) (hc : Γ ⊢[PRAAx] gcd q d ≐ one)
    (hM : Γ ⊢[PRAAx] le one M) (hHz : Γ ⊢[PRAAx] le (succ M) Hz) :
    Γ ⊢[PRAAx] le one (twistedResidue d q (pw d (phi q))*Lam wt (pw d (phi q)) (pairT M (fact Hz))) :=
  Common.one_le_mul _ _ (le_congr (.eqRefl _) (twisted_residue_power hq hd hc).eqSymm (le_refl one))
    (le_congr (.eqRefl _) (HarmonicChebyshev.lam_power hq hd _).eqSymm
      (HarmonicChebyshev.wt_positive d M (fact Hz) hd.andE₁ hM
        (dvd_le_of_pos (Primes.dvd_fact hHz) (Primes.fact_pos Hz))))

#print axioms twisted_residue_of_nonunit
#print axioms row_weight_power

end LeanProofs.IPRA.AnalyticNumberTheory.TwistedResidue

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceMassRow

open_ipra
variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- A prime is at least two. -/
theorem two_le_prime {d : PTm n} (hd : Γ ⊢[PRAAx] Primes.prime d) : Γ ⊢[PRAAx] le two d :=
  Mobius.prime_two hd

alias gcd_power_ramified := Totient.eqb_gcd_pw_self
export LeanProofs.IPRA.AnalyticNumberTheory.Order (phi_positive)
export LeanProofs.IPRA.AnalyticNumberTheory.HarmonicChebyshev (wt_positive lam_power)
export LeanProofs.IPRA.AnalyticNumberTheory.TwistedResidue
  (twisted_residue_of_nonunit twisted_residue_power row_weight_power)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceMassRow
