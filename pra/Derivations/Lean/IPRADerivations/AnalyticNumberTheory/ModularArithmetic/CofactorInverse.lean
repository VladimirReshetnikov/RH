import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Factorization.Valuation
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.PrimePowerInverse
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.PowerRemainder
import IPRADerivations.Foundations.ChineseRemainder

/-! # Inverting the prime-free part of a positive denominator

At precision p^h, invert the cofactor of b after removing its full power
of p. Multiplying this inverse by p^(R − v_p(b)) gives a weight whose
product with b is congruent to p^R whenever v_p(b) ≤ R. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (val cof_eq cof_not_dvd cof_eq_succ_pred pw_pos')
open LeanProofs.IPRA.AnalyticNumberTheory.PowerResidue (inv inv_spec_of_pos)
open LeanProofs.IPRA.Foundations.ChineseRemainder (rem_mul_right_congr)

set_option autoImplicit false
set_option maxHeartbeats 430000

variable {k : ℕ} {Γ : List (Fm PTm k)}

/-- The least nonnegative representative of the Bézout inverse. -/
def inverseResidue (u q : PTm k) : PTm k := rem (inv u q) q
theorem subst_inverseResidue {n : ℕ} (σ : Fin k → PTm n) (u q : PTm k) :
    Syn.subst σ (inverseResidue u q) = inverseResidue (Syn.subst σ u) (Syn.subst σ q) := by
  simp only [inverseResidue, rem, subst_ap2, subst_inv]

theorem inverse_residue_mul (u q : PTm k)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hg : Γ ⊢[PRAAx] gcd u q ≐ one) :
    Γ ⊢[PRAAx] rem (inverseResidue u q * u) q ≐ rem one q := by
  refine (rem_mul_right_congr u hq (Division.rem_idempotent (x := inv u q) hq)).eqTrans ?_
  exact (congrAp2 remF (mul_comm (inv u q) u) (.eqRefl q)).eqTrans (inv_spec_of_pos hq hg)

/-- The cofactor is a unit at every precision, including h = 0. -/
theorem cofactor_inverse_at_precision (p h d : PTm k)
    (hp : Γ ⊢[PRAAx] prime p) (hd : Γ ⊢[PRAAx] d ≐ succ (pred d)) :
    let q := pw p h
    let u := quo d (pw p (val p d))
    Γ ⊢[PRAAx] rem (inverseResidue u q * u) q ≐ rem one q := by
  intro q u
  have hu : Γ ⊢[PRAAx] u ≐ succ (pred u) := cof_eq_succ_pred hp.andE₁ hd
  exact inverse_residue_mul u q (pw_pos' (prime_eq_succ_pred hp) h)
    (AnalyticNumberTheory.Totient.coprime_pow hu (gcd_comm_one hu (gcd_prime hp (cof_not_dvd hp.andE₁ hd))) h)

/-- Reducing a multiple of the inverse before multiplying back by the cofactor
preserves the original numerator modulo p^h. -/
theorem mul_cofactor_at_precision (p h d x : PTm k)
    (hp : Γ ⊢[PRAAx] prime p) (hd : Γ ⊢[PRAAx] d ≐ succ (pred d)) :
    let q := pw p h
    let u := quo d (pw p (val p d))
    Γ ⊢[PRAAx] rem (rem (x * inverseResidue u q) q * u) q ≐ rem x q := by
  intro q u
  let v := inverseResidue u q
  have hq := pw_pos' (prime_eq_succ_pred hp) h
  have reorder : Γ ⊢[PRAAx] (x*v)*u ≐ (v*u)*x := by ipra_ring
  exact (rem_mul_right_congr u hq (Division.rem_idempotent (x := x*v) hq)).eqTrans
    ((congrAp2 remF reorder (.eqRefl q)).eqTrans
      ((rem_mul_right_congr x hq (cofactor_inverse_at_precision p h d hp hd)).eqTrans
        (congrAp2 remF (one_mul x) (.eqRefl q))))

def pairingWeight (p h R b : PTm k) : PTm k :=
  let t := val p b
  let u := quo b (pw p t)
  let q := pw p h
  rem (pw p (monus R t) * inverseResidue u q) q
ipra_subst pairingWeight [val, Search.mu, rem, quo, pw, subst_ap2, subst_pairT, subst_inverseResidue,
  PTm.subst_mul, PTm.subst_monus]

theorem pairing_weight_mul_cofactor (p h R b : PTm k) (hp : Γ ⊢[PRAAx] prime p)
    (hb : Γ ⊢[PRAAx] b ≐ succ (pred b)) :
    let t := val p b
    let u := quo b (pw p t)
    let q := pw p h
    Γ ⊢[PRAAx] rem (pairingWeight p h R b*u) q ≐ rem (pw p (monus R t)) q :=
  mul_cofactor_at_precision p h b (pw p (monus R (val p b))) hp hb

/-- Restoring the prime part gives the intended power of p. -/
theorem pairing_weight_mul_denominator (p h R b : PTm k)
    (hp : Γ ⊢[PRAAx] prime p) (hb : Γ ⊢[PRAAx] b ≐ succ (pred b))
    (budget : Γ ⊢[PRAAx] le (val p b) R) :
    Γ ⊢[PRAAx] rem (pairingWeight p h R b * b) (pw p h) ≐ rem (pw p R) (pw p h) := by
  let t := val p b
  let u := quo b (pw p t)
  let w := pairingWeight p h R b
  have hq := pw_pos' (prime_eq_succ_pred hp) h
  have reorder : Γ ⊢[PRAAx] w*b ≐ (w*u)*pw p t := by
    refine (congrMul (.eqRefl w) (cof_eq (m := b) hp.andE₁)).eqTrans ?_
    ipra_ring
  have exp := (mul_comm (pw p (monus R t)) (pw p t)).eqTrans (power_factor_of_le p budget).eqSymm
  exact (congrAp2 remF reorder (.eqRefl _)).eqTrans
    ((rem_mul_right_congr (pw p t) hq (pairing_weight_mul_cofactor p h R b hp hb)).eqTrans
      (congrAp2 remF exp (.eqRefl _)))

#print axioms inverse_residue_mul
#print axioms cofactor_inverse_at_precision
#print axioms mul_cofactor_at_precision
#print axioms pairing_weight_mul_cofactor
#print axioms pairing_weight_mul_denominator

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic
