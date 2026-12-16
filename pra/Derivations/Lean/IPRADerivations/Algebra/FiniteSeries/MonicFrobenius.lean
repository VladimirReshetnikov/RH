import IPRADerivations.Algebra.FiniteSeries.CoefficientFrobenius
import IPRADerivations.Algebra.FiniteSeries.PackedEvaluation
import IPRADerivations.Algebra.FiniteSeries.ScalarNilpotence
import IPRADerivations.Algebra.FiniteSeries.PrimeScalar
import IPRADerivations.Algebra.FiniteSeries.CoefficientPowers

/-! # Frobenius on a packed evaluation modulo a prime

Over coefficients modulo a prime `p`, `(A + B)^p = A^p + B^p`
(`coeff_frobenius_with_error`, whose error carries the factor `p`), and
`(a·Y)^p = a·Y^p` for a natural scalar `a` (Fermat). So the Frobenius of a
packed evaluation `Σ A_i·X^i` is `Σ A_i·(X^p)^i`: Frobenius acts on the
generator only. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory
open Primes (prime)
open Fermat (fermat_at subst_prime)
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_self')

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}

/-- Frobenius is additive modulo a prime. -/
theorem coeff_frobenius_add (p F R S A B : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw p F)) :
    Γ ⊢[PRAAx] coeffPower p F R S (coeffAdd p F A B) p ≐
      coeffAdd p F (coeffPower p F R S A p) (coeffPower p F R S B p) := by
  have h2 := hp.andE₁
  have pos := le_trans Common.one_le_two h2
  have e := coeff_frobenius_with_error p F R S A B p one h2 hF hR hp
  have p1 : Γ ⊢[PRAAx] pw p one ≐ p := pw_one p
  have ez : Γ ⊢[PRAAx] coeffScale p F p (frobeniusError p F R S B A p one) ≐ coeffZero p F :=
    ModularCoefficients.coeff_scale_dvd p F p _ pos (dvd_self' (Common.pos_of_one_le pos))
  have addz : Γ ⊢[PRAAx] coeffAdd p F (coeffPower p F R S A (pw p one)) (coeffZero p F) ≐
      coeffPower p F R S A (pw p one) :=
    (add_comm_vec _ _ _ _).eqTrans ((sum_congr _ _ (.eqRefl _)
      (one_fixes_power _ _ _ _ _ _ h2 hF hR).eqSymm).eqTrans
      ((zero_scalar _ _ _ _ pos).eqTrans (one_fixes_power _ _ _ _ _ _ h2 hF hR)))
  refine (coeff_power_congr _ _ _ _ (.eqRefl _) p1.eqSymm).eqTrans (e.eqTrans ?_)
  refine (sum_congr _ _ ((sum_congr _ _ (.eqRefl _) ez).eqTrans addz) (.eqRefl _)).eqTrans ?_
  exact sum_congr _ _ (coeff_power_congr _ _ _ _ (.eqRefl _) p1)
    (coeff_power_congr _ _ _ _ (.eqRefl _) p1)

/-- Frobenius fixes natural scalars: `(a·Y)^p = a·Y^p`. -/
theorem coeff_frobenius_scale (p F R S a Y : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw p F)) :
    Γ ⊢[PRAAx] coeffPower p F R S (coeffScale p F a Y) p ≐
      coeffScale p F a (coeffPower p F R S Y p) := by
  have pos := le_trans Common.one_le_two hp.andE₁
  refine (coeff_power_scaled _ _ _ _ _ _ _ hp.andE₁ hF hR).eqTrans ?_
  refine (coeff_scale_rem _ _ _ _ pos).eqTrans (Prf.eqTrans ?_ (coeff_scale_rem _ _ _ _ pos).eqSymm)
  ipra_rw [fermat_at hp a] using [subst_coeffScale]

/-- The zero coefficient is fixed by Frobenius. -/
theorem coeff_frobenius_zero (p F R S : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] coeffPower p F R S (coeffZero p F) p ≐ coeffZero p F := by
  have hM := prime_eq_succ_pred hp
  exact (coeff_power_congr _ _ _ _ (.eqRefl _) hM).eqTrans
    ((coeff_power_succ _ _ _ _ _ _).eqTrans (empty_product _ _ _ _ _))

/-- Frobenius of a packed evaluation acts on the generator. -/
theorem packed_eval_frobenius (p F R S X K A : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw p F)) :
    Γ ⊢[PRAAx] coeffPower p F R S (packedEval p F R S X K A) p ≐
      packedEval p F R S (coeffPower p F R S X p) K A := by
  have h2 := hp.andE₁
  unfold packedEval
  ipra_induct K using [subst_coeffPower,subst_coeffSum,subst_crossData]
  · exact (coeff_power_congr _ _ _ _ (coeff_sum_zero _ _ _ _) (.eqRefl _)).eqTrans
      ((coeff_frobenius_zero _ _ _ _ hp).eqTrans (coeff_sum_zero _ _ _ _).eqSymm)
  · ipra_step [ih] with [hp,hF,hR,h2] using [subst_coeffPower,subst_coeffSum,subst_crossData,subst_prime,pw]
    ipra_scope i sh Δ shifting [p,F,R,S,X,A]
    refine (coeff_power_congr _ _ _ _ (coeff_sum_succ _ _ _ _ _) (.eqRefl _)).eqTrans ?_
    refine (coeff_frobenius_add _ _ _ _ _ _ hp hF hR).eqTrans ?_
    refine Prf.eqTrans ?_ (coeff_sum_succ _ _ _ _ _).eqSymm
    refine sum_congr _ _ ih ?_
    refine (coeff_power_congr _ _ _ _ (monic_eval_term _ _ _ _ _ _ _) (.eqRefl _)).eqTrans ?_
    refine Prf.eqTrans ?_ (monic_eval_term _ _ _ _ _ _ _).eqSymm
    refine (coeff_frobenius_scale _ _ _ _ _ _ hp hF hR).eqTrans ?_
    exact scalar_right_congr _ _ _ (coeff_power_commute _ _ _ _ _ _ _ h2 hF hR)

#print axioms coeff_frobenius_add
#print axioms coeff_frobenius_scale
#print axioms packed_eval_frobenius

end LeanProofs.IPRA.Algebra.FiniteSeries
