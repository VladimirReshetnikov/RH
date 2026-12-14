import IPRADerivations.Algebra.FiniteSeries.CoefficientPowers
import IPRADerivations.Combinatorics.BinomialPrimePower

/-! # Frobenius with an explicit coefficient error

At exponent p^e the inner binomial terms carry a factor p.
Summing their quotients before scaling gives a witness for the
error in any coefficient algebra, including mixed characteristic. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.Combinatorics.Binomial (binom bden prime_dvd_prime_power_binom)
open LeanProofs.IPRA.Combinatorics.BinomialIdentities (binom_zero' binom_self')

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

private def middleBody : PTm 2 :=
  let x := fstT (var 1)
  let a := fstT (fstT x)
  let b := sndT (fstT x)
  let c := fstT (sndT x)
  let m := sndT (sndT x)
  let i := succ (var 0)
  coeffScale (fstT a) (sndT a) (quo (binom m i) (sndT (var 1)))
    (powerPair (fstT a) (sndT a) (fstT b) (sndT b) (fstT c) (sndT c) i (monus m i))

private theorem middle_at (q F R S A B p m j : PTm n) :
    Γ ⊢[PRAAx] inst2 middleBody j (pairT (rowData q F R S A B m) p) ≐
      coeffScale q F (quo (binom m (succ j)) p)
        (powerPair q F R S A B (succ j) (monus m (succ j))) := by
  ipra_eval [middleBody,rowData,subst_coeffScale,subst_powerPair,quo,binom,bden,Analysis.Products.fact]

def frobeniusError (q F R S A B p e : PTm n) :=
  let m := pw p e
  coeffSum middleBody q F (pred m) (pairT (rowData q F R S A B m) p)
omit [Coefficients] in
ipra_subst frobeniusError [subst_coeffSum,subst_rowData,pw]

private theorem middle_term (q F R S A B p e j : PTm n)
    (pos : Γ ⊢[PRAAx] le one q) (hp : Γ ⊢[PRAAx] prime p) (hj : Γ ⊢[PRAAx] lt j (pred (pw p e))) :
    let m := pw p e
    Γ ⊢[PRAAx] cell q F R S A B m (succ j) ≐
      coeffScale q F p (inst2 middleBody j (pairT (rowData q F R S A B m) p)) := by
  have hp' := Common.pos_of_two_le hp.andE₁
  have hi := le_congr (.eqRefl _) (Common.pos_pw hp' e).eqSymm (Order.succ_le_succ hj)
  have div := prime_dvd_prime_power_binom p e j hp hi
  have eq := (div_mod_at (x := binom (pw p e) (succ j)) hp').andE₁.eqTrans
    ((congrAdd (.eqRefl _) div).eqTrans (add_zero _))
  refine Prf.eqTrans ?_ (scalar_right_congr _ _ _ (middle_at _ _ _ _ _ _ _ _ _)).eqSymm
  refine Prf.eqTrans ?_ (scale_mul _ _ _ _ _ pos).eqSymm
  unfold cell
  have transport {a b : PTm n} (X : PTm n) (h : Γ ⊢[PRAAx] a ≐ b) :
      Γ ⊢[PRAAx] coeffScale q F a X ≐ coeffScale q F b X := by
    ipra_rw [h] using [subst_coeffScale]
  exact transport _ eq

private theorem middle_sum (q F R S A B p e : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hp : Γ ⊢[PRAAx] prime p) :
    let m := pw p e
    let x := pairT (rowData q F R S A B m) p
    Γ ⊢[PRAAx] row q F R S A B m (succ (pred m)) ≐
      coeffAdd q F (coeffPower q F R S B m) (coeffScale q F p (coeffSum middleBody q F (pred m) x)) := by
  have pos := le_trans Common.one_le_two hq
  dsimp only
  ipra_induct_upto (pred (pw p e)) using [pw,subst_row,subst_coeffPower,subst_coeffScale,subst_coeffAdd,
    subst_coeffSum,subst_rowData]
  · refine (row_one _ _ _ _ _ _ _ pos).eqTrans ?_
    unfold cell powerPair
    ipra_rw [binom_zero',monus_zero,coeff_sum_zero,scalar_zero_vec,coeff_power_zero,
      one_product _ _ _ _ _ _ pos] using [subst_coeffMul,subst_coeffPower,subst_coeffAdd,subst_coeffScale]
    refine (zero_add_product _ _ _ _ _ _ pos).eqSymm.eqTrans ?_
    exact (add_comm_vec _ _ _ _).eqTrans
      (sum_congr _ _ (coeff_power_unit _ _ _ _ _ _ hq hF hR) (.eqRefl _))
  · ipra_step [ih,hi] with [hp,pos] using [pw,subst_prime,subst_row,subst_coeffPower,subst_coeffScale,
      subst_coeffAdd,subst_coeffSum,subst_rowData]
    refine (row_succ _ _ _ _ _ _ _ _).eqTrans ?_
    refine (sum_congr _ _ ih (middle_term _ _ _ _ _ _ _ _ _ pos hp hi)).eqTrans ?_
    refine (add_assoc_vec _ _ _ _ _ pos).eqTrans (sum_congr _ _ (.eqRefl _) ?_)
    exact (scalar_sum_vec _ _ _ _ _ pos).eqSymm.eqTrans
      (scalar_right_congr _ _ _ (coeff_sum_succ _ _ _ _ _).eqSymm)

theorem coeff_frobenius_with_error (q F R S A B p e : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hp : Γ ⊢[PRAAx] prime p) :
    let m := pw p e
    Γ ⊢[PRAAx] coeffPower q F R S (coeffAdd q F A B) m ≐
      coeffAdd q F (coeffAdd q F (coeffPower q F R S A m)
        (coeffScale q F p (frobeniusError q F R S B A p e))) (coeffPower q F R S B m) := by
  let m := pw p e
  have pos := le_trans Common.one_le_two hq
  have first : Γ ⊢[PRAAx] row q F R S B A m m ≐ row q F R S B A m (succ (pred m)) := by
    have transport {a b : PTm n} (h : Γ ⊢[PRAAx] a ≐ b) :
        Γ ⊢[PRAAx] row q F R S B A m a ≐ row q F R S B A m b := by
      ipra_rw [h] using [subst_row]
    exact transport (Common.pos_pw (Common.pos_of_two_le hp.andE₁) e)
  refine (coeff_power_congr _ _ _ _ (add_comm_vec _ _ _ _) (.eqRefl _)).eqTrans ?_
  refine (binomial _ _ _ _ _ _ _ hq hF hR).eqTrans ((row_succ _ _ _ _ _ _ _ _).eqTrans ?_)
  refine sum_congr _ _ (first.eqTrans (middle_sum _ _ _ _ _ _ _ _ hq hF hR hp)) ?_
  unfold cell powerPair
  ipra_rw [binom_self',monus_self,coeff_power_zero,one_product _ _ _ _ _ _ pos]
    using [subst_coeffMul,subst_coeffPower,subst_coeffScale]
  exact (coeff_mul_comm _ _ _ _ _ _ pos hF).eqTrans (coeff_power_unit _ _ _ _ _ _ hq hF hR)

#print axioms subst_frobeniusError
#print axioms coeff_frobenius_with_error

end LeanProofs.IPRA.Algebra.FiniteSeries
