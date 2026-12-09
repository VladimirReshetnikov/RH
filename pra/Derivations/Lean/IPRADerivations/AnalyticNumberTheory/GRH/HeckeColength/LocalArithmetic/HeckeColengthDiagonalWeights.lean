import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Factorization.Valuation
import IPRADerivations.AnalyticNumberTheory.Riemann.PrimeCriteria.PowerResidue
import IPRADerivations.Foundations.ChineseRemainder
import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Residue.ModArith

/-! Compute the scaled reciprocal of the original pairing
denominator at any prime-power precision. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthDiagonalWeights

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (val cof_eq cof_not_dvd cof_eq_succ_pred pw_pos')
open LeanProofs.IPRA.AnalyticNumberTheory.PowerResidue (inv inv_spec)
open LeanProofs.IPRA.Foundations.ChineseRemainder (rem_eq_of_eq rem_mul_right_congr)

set_option autoImplicit false
set_option maxHeartbeats 430000

variable {k : ℕ} {Γ : List (Fm PTm k)}

/-- The unsigned inverse coefficient from `PowerResidue.inv`,
reduced at the prescribed modulus. -/
def inverseResidue (u q : PTm k) : PTm k := rem (inv u q) q
theorem subst_inverseResidue {n : ℕ} (σ : Fin k → PTm n) (u q : PTm k) :
    Syn.subst σ (inverseResidue u q) = inverseResidue (Syn.subst σ u) (Syn.subst σ q) := by
  simp only [inverseResidue, inv, PowerResidue.bC, PowerResidue.bS, PowerResidue.bT,
    rem, gcd, subst_ex2, subst_ap2, subst_eqb, Bezout.subst_cur, PTm.subst_add, PTm.subst_mul,
    PTm.subst_monus, PTm.subst_pred, one, ConciseIPRA.PTm.subst_zero, ConciseIPRA.PTm.subst_succ]

/-- The computed inverse pays exactly one in the prescribed modulus. -/
theorem inverse_residue_mul (u q : PTm k)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hg : Γ ⊢[PRAAx] gcd u q ≐ one) :
    Γ ⊢[PRAAx] rem (inverseResidue u q * u) q ≐ rem one q := by
  refine (rem_mul_right_congr u hq (rem_rem' _ hq)).eqTrans ?_
  refine (congrAp2 remF (mul_comm (inv u q) u) (.eqRefl q)).eqTrans ?_
  refine .orE (lt_or_le q two) ?_ ?_
  · have hq1 : (lt q two :: Γ) ⊢[PRAAx] q ≐ one :=
      le_antisymm (Order.le_of_lt_succ Prf.hyp0) (Common.one_le_of_pos hq.wk)
    exact (congrAp2 remF (.eqRefl _) hq1).eqTrans
      ((AnalyticNumberTheory.Euler.rem_one _).eqTrans
        ((AnalyticNumberTheory.Euler.rem_one one).eqSymm.eqTrans (congrAp2 remF (.eqRefl one) hq1.eqSymm)))
  · exact inv_spec Prf.hyp0 hg.wk

private theorem cofactor_coprime_at_precision (p b h : PTm k)
    (hp : Γ ⊢[PRAAx] prime p) (hb : Γ ⊢[PRAAx] b ≐ succ (pred b)) :
    Γ ⊢[PRAAx] gcd (quo b (pw p (val p b))) (pw p h) ≐ one := by
  let u := quo b (pw p (val p b))
  have h₂ := hp.andE₁
  have hu : Γ ⊢[PRAAx] u ≐ succ (pred u) := cof_eq_succ_pred h₂ hb
  exact AnalyticNumberTheory.Totient.coprime_pow hu (gcd_comm_one hu (gcd_prime hp (cof_not_dvd h₂ hb))) h

/-- The finite scaled reciprocal of the pairing denominator b'.
The valuation is removed before inversion in the original modulus. -/
def pairingWeight (p h R b : PTm k) : PTm k :=
  let t := val p b
  let u := quo b (pw p t)
  let q := pw p h
  rem (pw p (monus R t) * inverseResidue u q) q
ipra_subst pairingWeight [val, Search.mu, rem, quo, pw, subst_ap2, subst_pairT, subst_inverseResidue,
  PTm.subst_mul, PTm.subst_monus]

/-- At the actual original valuation budget, the diagonal factor and
its original denominator multiply to the prescribed scalar. -/
theorem pairing_weight_mul_denominator (p h R b : PTm k)
    (hp : Γ ⊢[PRAAx] prime p) (hb : Γ ⊢[PRAAx] b ≐ succ (pred b))
    (budget : Γ ⊢[PRAAx] le (val p b) R) :
    Γ ⊢[PRAAx] rem (pairingWeight p h R b * b) (pw p h) ≐ rem (pw p R) (pw p h) := by
  let t := val p b
  let u := quo b (pw p t)
  let q := pw p h
  let inv := inverseResidue u q
  let s := pw p (monus R t)
  let z := s * pw p t
  have h₂ := hp.andE₁
  have hq := pw_pos' (prime_eq_succ_pred hp) h
  have weight := inverse_residue_mul u q hq (cofactor_coprime_at_precision p b h hp hb)
  have eqB : Γ ⊢[PRAAx] b ≐ pw p t * u := cof_eq h₂
  have join : Γ ⊢[PRAAx] (s * inv) * b ≐ (inv*u) * z := by
    refine (congrMul (.eqRefl (s*inv)) eqB).eqTrans ?_
    dsimp [z]
    ipra_ring
  have exp : Γ ⊢[PRAAx] z ≐ pw p R := by
    have add : Γ ⊢[PRAAx] monus R t + t ≐ R :=
      (add_comm _ _).eqTrans (eq_add_of_le budget).eqSymm
    exact (pw_add p (monus R t) t).eqSymm.eqTrans (congrAp2 powF add (.eqRefl p))
  exact (rem_mul_right_congr b hq (rem_rem' _ hq)).eqTrans
    ((congrAp2 remF join (.eqRefl q)).eqTrans
      ((rem_mul_right_congr z hq weight).eqTrans
        (congrAp2 remF ((one_mul z).eqTrans exp) (.eqRefl q))))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthDiagonalWeights
