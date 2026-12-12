import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassDefect

/-! Increment the native Möbius counters at one prime index.
An absent prime preserves the two signs, a simple one swaps them,
and a square divisor kills both. No factor enumeration is supplied. -/

set_option autoImplicit false
set_option maxHeartbeats 145000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborCyclotomic

open_ipra
open LeanProofs.IPRA.Analysis

open SourceCoefficientReductionSignedScalar (signed signed_congr_parts subst_signed)
open LeanProofs.IPRA.Foundations
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Foundations.FilteredEnumeration (rank rank_zero rank_succ sel_spec sel_rank)
open LeanProofs.IPRA.AnalyticNumberTheory.EulerProduct (eB inst2_e pB F₁ F₂ PP inst2_pB inst2_F₁ inst2_F₂)
open LeanProofs.IPRA.AnalyticNumberTheory.FactorVector (R R_succ subst_R subst_val)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (isP isP_01 prime_of_isP val val_dvd val_not_dvd val_eq_succ_pred_of_dvd)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)

variable {n : ℕ} {Γ : List (Fm PTm n)} {i k p q : PTm n}

open LeanProofs.IPRA.DiophantineNumberTheory.Coprime
open LeanProofs.IPRA.AnalyticNumberTheory.ValuationAdd (dvd_of_le_val le_val_of_dvd)
open SpreadNeighborIdeal (step subst_step)
open SourceCoefficientReductionSignedScalar (signed_congr signed_mul signed_zero)
open LeanProofs.IPRA.AnalyticNumberTheory.Mobius (muP muN om sq)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalSyntheticDivision (qmul_congr)

variable {e d g : PTm n}

open LeanProofs.IPRA.Signum (sg sg_zero sg_succ)
open LeanProofs.IPRA.AnalyticNumberTheory.Mobius (inst2_om inst2_sq)

theorem skip_val (hd : Γ ⊢[PRAAx] le one d) (h : Γ ⊢[PRAAx] inst2 eB p d ≐ zero)
    (h₁ : Γ ⊢[PRAAx] isP p ≐ one) : Γ ⊢[PRAAx] val p d ≐ zero := by
  rw [inst2_e] at h
  apply ValuationMul.val_zero_of_not_dvd (prime_of_isP h₁).andE₁ (Common.pos_of_one_le hd)
  exact Valuation.ne_of_eqb_zero ((one_mul _).eqSymm.eqTrans ((congrMul h₁.eqSymm (.eqRefl _)).eqTrans h))

theorem om_next (p d : PTm n) :
    Γ ⊢[PRAAx] om (succ p) d ≐ om p d + isP p*sg (val p d) := by
  rw [← inst2_om]
  exact sum_succ' _ _ _

theorem sq_next (p d : PTm n) :
    Γ ⊢[PRAAx] sq (succ p) d ≐ sq p d + isP p*sg (monus (val p d) one) := by
  rw [← inst2_sq]
  exact sum_succ' _ _ _

theorem mobius_skip (hd : Γ ⊢[PRAAx] le one d) (h : Γ ⊢[PRAAx] inst2 eB p d ≐ zero) :
    Γ ⊢[PRAAx] (muP (succ p) d ≐ muP p d) ⋏ (muN (succ p) d ≐ muN p d) := by
  have e : Γ ⊢[PRAAx] (om (succ p) d ≐ om p d) ⋏ (sq (succ p) d ≐ sq p d) := by
    ipra_rcases isP_01 p as a | a with [hd,h]
    · ipra_rw [om_next,sq_next,a,zero_mul,zero_mul,add_zero,add_zero]
      exact .andI (.eqRefl _) (.eqRefl _)
    · ipra_rw [om_next,sq_next,skip_val hd h a,zero_monus,sg_zero,mul_zero,add_zero,add_zero] using [sg]
      exact .andI (.eqRefl _) (.eqRefl _)
  unfold muP muN
  ipra_rw [e.andE₁,e.andE₂]
  exact .andI (.eqRefl _) (.eqRefl _)

theorem mobius_flip (h : Γ ⊢[PRAAx] isP p ≐ one) (t : Γ ⊢[PRAAx] val p d ≐ one) :
    Γ ⊢[PRAAx] (muP (succ p) d ≐ muN p d) ⋏ (muN (succ p) d ≐ muP p d) := by
  have u : Γ ⊢[PRAAx] om (succ p) d ≐ succ (om p d) := by
    ipra_rw [om_next,t,h,sg_succ zero] using [sg]
    ipra_ring
  have v : Γ ⊢[PRAAx] sq (succ p) d ≐ sq p d := by
    ipra_rw [sq_next,t,monus_self,sg_zero,mul_zero,add_zero] using [sg]
  have b := Common.congrEqb v (.eqRefl zero)
  have f := congrAp2 remF u (.eqRefl two)
  have y := Mobius.par_succ (Γ := Γ) (om p d)
  exact .andI (congrMul b ((Common.congrEqb f (.eqRefl _)).eqTrans y.andE₁))
    (congrMul b ((Common.congrEqb f (.eqRefl _)).eqTrans y.andE₂))

theorem mobius_vanish (h : Γ ⊢[PRAAx] isP p ≐ one) (t : Γ ⊢[PRAAx] le two (val p d)) :
    Γ ⊢[PRAAx] (muP (succ p) d ≐ zero) ⋏ (muN (succ p) d ≐ zero) := by
  have v : Γ ⊢[PRAAx] sq (succ p) d ≐ succ (sq p d) := by
    have c := FactorVector.two_eq t
    ipra_rw [sq_next,c,succ_monus_succ,monus_zero,sg_succ,h] using [sg]
    ipra_ring
  have z := (Common.congrEqb v (.eqRefl zero)).eqTrans (eqb_of_ne (.impI (succ_ne_zero' _ Prf.hyp0)))
  exact .andI (mul_eq_zero_of_left z) (mul_eq_zero_of_left z)

#print axioms mobius_skip
#print axioms mobius_flip
#print axioms mobius_vanish

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborCyclotomic
