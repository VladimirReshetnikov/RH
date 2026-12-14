import IPRADerivations.Algebra.FiniteSeries.RamifiedLogOff
import IPRADerivations.Algebra.FiniteSeries.SparseEvaluation

/-! # Ramified logarithms through degree p

For positive first index the outer powers have degree at least p+1.
Projection kills the remaining row because its first index is zero.
This includes empty positive-degree truncations. -/

set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.AnalyticNumberTheory
open Primes (prime)
open Fermat (subst_prime)
open LeanProofs.IPRA.Foundations.SequenceComposition (sequence_eq_of_entries)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem jet_add_zero_zero (q F N : PTm n) :
    Γ ⊢[PRAAx] jetAdd q F N (jetZero q F N) (jetZero q F N) ≐ jetZero q F N := by
  refine sequence_eq_of_entries _ _ _ _ _ ?_
  ipra_enter [hi] using [subst_jetAdd,subst_jetZero]
  refine (jet_add_at _ _ _ _ _ _ hi).eqTrans ?_
  exact (sum_congr _ _ (jet_zero_at _ _ _ _ hi) (jet_zero_at _ _ _ _ hi)).eqTrans
    ((empty_add_empty _ _).eqTrans (jet_zero_at _ _ _ _ hi).eqSymm)

theorem jet_map_sum_zero (f g : PTm 2) (Q D R S p I r s x N m y : PTm n)
    (hom : Γ ⊢[PRAAx] coeffHom f Q D R S p I r s x)
    (rows : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      jetMap f (Syn.shift N) (Syn.shift x) (inst2 g (var 0) (Syn.shift y)) ≐
        jetZero (Syn.shift p) (Syn.shift I) (Syn.shift N))) :
    Γ ⊢[PRAAx] jetMap f N x (jetSum g Q D N m y) ≐ jetZero p I N := by
  ipra_induct_upto m using [subst_jetMap,subst_jetSum,subst_jetZero]
  · exact (jet_map_congr f _ _ (jet_sum_zero g _ _ _ _)).eqTrans
      (jet_map_zero _ _ _ _ _ _ _ _ _ _ _ hom)
  · ipra_step [ih,hi] with [hom] using [subst_coeffHom,subst_jetMap,subst_jetSum,subst_jetZero]
    refine (jet_map_congr f _ _ (jet_sum_succ g _ _ _ _ _)).eqTrans ?_
    refine (jet_map_add _ _ _ _ _ _ _ _ _ _ _ _ _ hom).eqTrans ?_
    exact (jet_add_congr _ _ _ ih (rows.allOpen.wk2.impE hi)).eqTrans (jet_add_zero_zero _ _ _)

theorem ramified_outer_term_short (p h D R S N ρ U V Y χ ω a b : PTm n)
    (hp : Γ ⊢[PRAAx] le one p) (short : Γ ⊢[PRAAx] le N (succ p))
    (low : Γ ⊢[PRAAx] jetVanish (pw p h) D N Y one) (ha : Γ ⊢[PRAAx] le one a) :
    Γ ⊢[PRAAx] ramifiedOuterTerm p h D R S N ρ U V Y χ ω a b ≐ jetZero (pw p h) D N := by
  have first : Γ ⊢[PRAAx] succ p ≐ two + one * pred p :=
    (congrSucc (Common.pos_of_one_le hp)).eqTrans (by ipra_ring)
  refine jet_act_power_out _ _ _ _ _ _ _ _ low (le_trans short ?_)
  exact le_congr first.eqSymm (.eqRefl _) (Common.add_le_add (le_refl two)
    (mul_le_mul_right (pred p) (le_trans ha (le_add_right a b))))

theorem jet_map_ramified_outer_short (f : PTm 2) (p h D I R S r s x N d ρ U V Y χ ω : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (h₃ : Γ ⊢[PRAAx] le (succ two) p)
    (hD : Γ ⊢[PRAAx] le one D)
    (hom : Γ ⊢[PRAAx] coeffHom f (pw p h) D R S p I r s x)
    (kill : Γ ⊢[PRAAx] inst2 f ρ x ≐ coeffZero p I)
    (short : Γ ⊢[PRAAx] le N (succ p)) (low : Γ ⊢[PRAAx] jetVanish (pw p h) D N Y one) :
    Γ ⊢[PRAAx] jetMap f N x (ramifiedOuterSum p h D R S N d ρ U V Y χ ω) ≐ jetZero p I N := by
  refine jet_map_sum_zero f ramifiedOuterBody _ _ _ _ _ _ _ _ _ _ _ _ hom ?_
  ipra_enter [_hi] with [hp,h₃,hD,hom,kill,short,low] using
    [subst_prime,subst_coeffHom,pw,subst_inst2,subst_coeffZero,subst_jetMap,subst_jetZero,
      subst_jetVanish,subst_ramifiedOuterData]
  ipra_scope i sh Δ shifting [d]
  refine (jet_map_congr _ _ _ (ramified_outer_at _ _ _ _ _ _ _ _ _ _ _ _ _ _)).eqTrans ?_
  ipra_cases (zero_or_succ (quo i (succ d'))) as [z,pos] with [hp,h₃,hD,hom,kill,short,low]
  · refine (jet_map_act _ _ _ _ _ _ _ _ _ _ _ _ _ hom).eqTrans ?_
    refine (jet_act_congr _ _ _ _ _ ?_ (.eqRefl _)).eqTrans (jet_act_coeff_zero _ _ _ _ _ _)
    exact coeff_map_ramified_outer_zero _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp h₃ hD hom kill (.orI₁ z)
  · exact (jet_map_congr _ _ _ (ramified_outer_term_short _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (le_trans Common.one_le_two hp.andE₁) short low (Common.one_le_of_pos pos))).eqTrans
      (jet_map_zero _ _ _ _ _ _ _ _ _ _ _ hom)

#print axioms jet_add_zero_zero
#print axioms jet_map_sum_zero
#print axioms ramified_outer_term_short
#print axioms jet_map_ramified_outer_short

end LeanProofs.IPRA.Algebra.FiniteSeries
