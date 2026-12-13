import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassTensorDiscriminant

/-! Conductor-only integral multiples for the cyclotomic and tensor discriminants. The tensor bound is coarse and does not require the exact cyclotomic discriminant formula. -/

set_option autoImplicit false
set_option maxHeartbeats 210000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborTraceReduction

open_ipra
open LeanProofs.IPRA.Analysis

variable {n : ℕ} {Γ : List (Fm PTm n)}

open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime
open SpreadNeighborDeterminantDivisor (weak_inverse_balance scalar_divisor)
open SpreadNeighborCoefficientCount (block_det block_integral)
open SpreadNeighborCyclotomic (basis_metric)
open CenteredGeometricPrimeModelGuard (totient_positive)

variable {q : PTm n}

theorem divides_power (hq : Γ ⊢[PRAAx] le two q) :
    Γ ⊢[PRAAx] dvd (disc q) (pw q (phi q)) := by
  have h := le_trans (le_succ_self one) hq
  have p := disc_positive hq
  have s := Common.pos_of_one_le p
  have e := weak_inverse_balance p (measured h) (auxiliary_signed h) (criterion hq)
  exact dvd_sub' s (dvd_congr e (dvd_mul' s _ (dvd_self' s))) (dvd_mul' s _ (dvd_self' s))

theorem tensor_divides (hq : Γ ⊢[PRAAx] le two q) :
    Γ ⊢[PRAAx] dvd (traceDisc q) (pw (num 9239*disc q) (phi q*two)) := by
  have h := le_trans (le_succ_self one) hq
  have e := tensor_balance (totient_positive _ h) block_integral (basis_metric h).andE₁ block_det
    (measured h) (tensor_measure h)
  have s := Common.pos_of_one_le (tensor_disc_positive hq)
  exact scalar_divisor s e (dvd_congr (monus_zero _).eqSymm (dvd_self' s))
    (dvd_congr (zero_monus _).eqSymm (dvd_congr_left s.eqSymm (dvd_zero _)))

def envelope (q : PTm n) := pw (num 9239*pw q (phi q)) (phi q*two)

ipra_subst envelope [pw,phi]

theorem divides_envelope (hq : Γ ⊢[PRAAx] le two q) :
    Γ ⊢[PRAAx] dvd (traceDisc q) (envelope q) := by
  have h := Common.pos_of_one_le (disc_positive hq)
  have e := eq_of_dvd' h (divides_power hq)
  have k := Common.one_le_mul (num 9239) _ (by ipra_le!) (disc_positive hq)
  have v := Common.pos_of_one_le (pw_one_le k (phi q*two))
  refine dvd_trans' (Common.pos_of_one_le (tensor_disc_positive hq)) v (tensor_divides hq) ?_
  exact dvd_of_eq' v ((congrAp2 powF (.eqRefl _) ((congrMul (.eqRefl _) e).eqTrans
    (mul_assoc _ _ _).eqSymm)).eqTrans (pw_mul_bases _ _ _))

theorem bound (hq : Γ ⊢[PRAAx] le two q) :
    Γ ⊢[PRAAx] le (traceDisc q) (envelope q) := by
  have h := pw_one_le (le_trans (le_succ_self one) hq) (phi q)
  have p := pw_one_le (Common.one_le_mul (num 9239) _ (by ipra_le!) h) (phi q*two)
  exact dvd_le' (Common.pos_of_one_le (tensor_disc_positive hq)) (divides_envelope hq)
    (Common.pos_of_one_le p)

#print axioms divides_power
#print axioms divides_envelope
#print axioms bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborTraceReduction
