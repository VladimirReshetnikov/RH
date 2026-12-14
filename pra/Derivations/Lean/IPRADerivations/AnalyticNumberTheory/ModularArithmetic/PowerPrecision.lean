import IPRADerivations.Algebra.PowerDifference
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.DivisorReduction
import IPRADerivations.DiophantineNumberTheory.ModularCertificate
import IPRADerivations.Foundations.CrtCoprime
import IPRADerivations.Core.InductTactics
import IPRADerivations.Core.RewriteTactics

/-! # Increasing the precision of a power congruence

For x ≡ y modulo p, the geometric factor in x^p − y^p is
divisible by p. Each iteration of the p-th power thus gains
a factor of p in the modulus, even when p is composite. -/

set_option autoImplicit false
set_option maxHeartbeats 1550000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic

open_ipra
open LeanProofs.IPRA.Algebra.PowerDifference (gd gd_zero gd_succ power_diff)
open LeanProofs.IPRA.Foundations.ChineseRemainder (rem_eq_of_eq eq_add_quo_of_rem_eq rem_mul_congr_both)
open LeanProofs.IPRA.Foundations.CrtCoprime (rem_down)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_of_eq' eq_of_dvd')
open LeanProofs.IPRA.DiophantineNumberTheory.ModularCertificate (rem_add_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem geometric_factor_residue (p x y i : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (eq : Γ ⊢[PRAAx] rem x p ≐ rem y p) :
    Γ ⊢[PRAAx] rem (gd x y (succ i)) p ≐ rem (succ i * pw y i) p := by
  ipra_induct i using [gd,rem,pw]
  · ipra_rw [gd_succ,gd_zero,pw_zero] using [rem]
    exact congrAp2 remF (by ipra_ring) (.eqRefl _)
  · ipra_step [ih] with [hp,eq] using [gd,rem,pw]
    have pos := Common.pos_of_two_le hp
    refine (congrAp2 remF (gd_succ _ _ _) (.eqRefl _)).eqTrans ?_
    refine (rem_add_congr pos (rem_mul_congr_both pos eq ih) (.eqRefl _)).eqTrans ?_
    refine congrAp2 remF ?_ (.eqRefl _)
    ipra_rw [pw_succ]
    ipra_ring

theorem geometric_factor_multiple (p x y : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (eq : Γ ⊢[PRAAx] rem x p ≐ rem y p) :
    Γ ⊢[PRAAx] dvd p (gd x y p) := by
  have pos := Common.pos_of_two_le hp
  have low := geometric_factor_residue p x y (pred p) hp eq
  ipra_rw [← pos] at low using [gd,rem]
  exact low.eqTrans (dvd_of_eq' pos (.eqRefl _))

theorem power_precision_step (p k x y : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hk : Γ ⊢[PRAAx] le one k)
    (eq : Γ ⊢[PRAAx] rem x (pw p k) ≐ rem y (pw p k)) :
    Γ ⊢[PRAAx] rem (pw x p) (pw p (succ k)) ≐ rem (pw y p) (pw p (succ k)) := by
  let M := pw p k
  let D := gd x y p
  have pos := Common.pos_of_two_le hp
  have high := Common.pos_pw pos k
  have split := eq_add_quo_of_rem_eq high eq
  have low := rem_down pos high (base_divides_power _ _ hp hk) eq
  have mult := eq_of_dvd' pos (geometric_factor_multiple _ _ _ hp low)
  ipra_rw [pw_succ] using [rem]
  refine rem_eq_of_eq (Common.pos_mul high pos) (k₁ := quo y M * quo D p) (k₂ := quo x M * quo D p) ?_
  unfold M D
  ipra_lc natEq (power_diff (Γ := Γ) x y p) +
    Groth.ι (Q.mk _ (p * quo (gd x y p) p)) * natEq split +
    (Groth.ι (Q.mk _ x) - Groth.ι (Q.mk _ y)) * natEq mult

theorem power_precision (p i x y : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (eq : Γ ⊢[PRAAx] rem x p ≐ rem y p) :
    Γ ⊢[PRAAx] rem (pw x (pw p i)) (pw p (succ i)) ≐ rem (pw y (pw p i)) (pw p (succ i)) := by
  ipra_induct i using [rem,pw]
  · ipra_rw [pw_zero,pw_one,pw_one,pw_one] using [rem,pw]
    exact eq
  · ipra_step [ih] with [hp] using [rem,pw]
    have step := power_precision_step _ _ _ _ hp (Common.one_le_succ (var 0)) ih
    ipra_rw [pw_pow,pw_pow,← pw_succ] at step using [rem,pw]
    exact step

#print axioms geometric_factor_residue
#print axioms geometric_factor_multiple
#print axioms power_precision_step
#print axioms power_precision

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic
