import IPRADerivations.Algebra.FiniteSeries.Binomial
import IPRADerivations.Algebra.FiniteSeries.Extend
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.Fermat

/-! # Frobenius on truncated series in characteristic p

The coefficient programs need only one additional law. Multiples of
the modulus act as zero, even on unreduced input codes. We use the
binomial expansion and discard the interior of the row by divisibility. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (prime_dvd_binom subst_prime)
open LeanProofs.IPRA.Combinatorics.Binomial (binom)
open LeanProofs.IPRA.Combinatorics.BinomialIdentities (binom_zero' binom_self')
open LeanProofs.IPRA.Combinatorics.BinomialTheorem (congrBinom)
open LeanProofs.IPRA.Foundations.SequenceComposition (sequence_congr_bounded)

class ModularCoefficients [Coefficients] : Prop where
  coeff_scale_dvd {n : ℕ} {Γ : List (Fm PTm n)} (p F a V : PTm n)
    (hp : Γ ⊢[PRAAx] le one p) (h : Γ ⊢[PRAAx] dvd p a) :
    Γ ⊢[PRAAx] coeffScale p F a V ≐ coeffZero p F

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

/-- The two extreme cells are already reduced by the power and unit laws. -/
theorem jet_cell_zero (q F R S N A B m : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    Γ ⊢[PRAAx] jetCell q F R S N A B m zero ≐ jetPower q F R S N B m := by
  unfold jetCell jetPair
  ipra_rw [binom_zero',monus_zero,jet_power_zero] using [subst_jetScale,subst_jetMul,subst_jetPower]
  refine (jet_scale_mul q F R S N one _ _ (le_trans Common.one_le_two hq)).eqSymm.eqTrans ?_
  exact (jet_mul_congr _ _ _ _ _ (jet_unit_one _ _ _ _ _ hq hF hR) (.eqRefl _)).eqTrans
    (jet_power_unit _ _ _ _ _ _ _ hq hF hR)

theorem jet_cell_self (q F R S N A B m : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    Γ ⊢[PRAAx] jetCell q F R S N A B m m ≐ jetPower q F R S N A m := by
  refine Prf.eqTrans ?_ (jet_cell_zero q F R S N B A m hq hF hR)
  unfold jetCell jetPair
  ipra_rw [binom_self',binom_zero',monus_self,monus_zero] using [subst_jetScale,subst_jetMul,subst_jetPower]
  exact jet_scale_congr _ _ _ (.eqRefl _) (jet_mul_comm _ _ _ _ _ _ _ (le_trans Common.one_le_two hq) hF)

variable [ModularCoefficients]

theorem jet_scale_dvd (p F N a A : PTm n) (hp : Γ ⊢[PRAAx] le one p) (h : Γ ⊢[PRAAx] dvd p a) :
    Γ ⊢[PRAAx] jetScale p F N a A ≐ jetZero p F N := by
  apply sequence_congr_bounded jetScaleBody (var 1)
  ipra_enter [_hi] with [hp,h] using [subst_jetScaleData,subst_coeffZero,dvd]
  exact (jet_scale_body _ _ _ _ _).eqTrans (ModularCoefficients.coeff_scale_dvd _ _ _ _ hp h)

theorem jet_cell_vanish (p F R S N A B i : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hi : Γ ⊢[PRAAx] lt i p) (lo : Γ ⊢[PRAAx] le one i) :
    Γ ⊢[PRAAx] jetCell p F R S N A B p i ≐ jetZero p F N := by
  have pos := le_trans Common.one_le_two hp.andE₁
  have ep := Common.pos_of_one_le pos
  have ei := Common.pos_of_one_le lo
  have bound := Common.le_of_lt_succ (le_congr (congrSucc ei) ep hi)
  exact jet_scale_dvd p F N (binom p i) _ pos
    (dvd_congr (congrBinom (.eqRefl p) ei.eqSymm) (prime_dvd_binom hp ep bound))

/-- The row up to but excluding its final cell is exactly B^p. -/
theorem jet_prime_row (p F R S N A B : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw p F)) :
    Γ ⊢[PRAAx] jetRow p F R S N A B p p ≐ jetPower p F R S N B p := by
  have pos := le_trans Common.one_le_two hp.andE₁
  refine Prf.eqTrans ?_ ((jet_row_one p F R S N A B p pos).eqTrans
    (jet_cell_zero _ _ _ _ _ _ _ _ hp.andE₁ hF hR))
  apply jet_sum_extend jetRowBody p F N one p _ pos pos
  ipra_enter [hi,lo] with [hp] using [subst_tripleData,subst_jetZero,subst_prime]
  exact (jet_row_body _ _ _ _ _ _ _ _ _).eqTrans (jet_cell_vanish _ _ _ _ _ _ _ _ hp hi lo)

theorem jet_frobenius_add (p F R S N A B : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw p F)) :
    Γ ⊢[PRAAx] jetPower p F R S N (jetAdd p F N A B) p ≐
      jetAdd p F N (jetPower p F R S N A p) (jetPower p F R S N B p) := by
  refine (jet_binomial _ _ _ _ _ _ _ _ hp.andE₁ hF hR).eqTrans ((jet_row_succ _ _ _ _ _ _ _ _ _).eqTrans ?_)
  exact (jet_add_congr _ _ _ (jet_prime_row _ _ _ _ _ _ _ hp hF hR)
    (jet_cell_self _ _ _ _ _ _ _ _ hp.andE₁ hF hR)).eqTrans (jet_add_comm _ _ _ _ _)

#print axioms ModularCoefficients.coeff_scale_dvd
#print axioms jet_cell_zero
#print axioms jet_cell_self
#print axioms jet_scale_dvd
#print axioms jet_cell_vanish
#print axioms jet_prime_row
#print axioms jet_frobenius_add

end LeanProofs.IPRA.Algebra.FiniteSeries
