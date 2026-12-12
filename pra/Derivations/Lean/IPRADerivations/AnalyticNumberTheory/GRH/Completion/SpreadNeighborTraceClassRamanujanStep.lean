import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSieve

/-! Match the compressed trace and degree updates to the Möbius
counters. A simple prime in the frequency order contributes the
factor −p^(a−1), exactly absorbing the factor p−1 in its totient. -/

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

def agreement (p q k : PTm n) :=
  let d := step k q
  ratio (traceAt p q k) (sizeAt p d) (sizeAt p q) (muP p d) (muN p d)

ipra_subst agreement [subst_step,subst_ratio,subst_traceAt,subst_sizeAt,Mobius.muP,Mobius.muN,Mobius.om,Mobius.sq]

theorem agreement_skip (hq : Γ ⊢[PRAAx] le one q)
    (h : Γ ⊢[PRAAx] inst2 eB p q ≐ zero) (ih : Γ ⊢[PRAAx] agreement p q k) :
    Γ ⊢[PRAAx] agreement (succ p) q k := by
  have hd := order_positive k hq
  have t := skip_divisor hd (order_divides k hq) h
  have z := mobius_skip hd t
  unfold agreement
  dsimp only
  ipra_rw [trace_skip k h,size_skip h,size_skip t,z.andE₁,z.andE₂] using [subst_ratio]
  exact ih

theorem agreement_full (hq : Γ ⊢[PRAAx] le one q)
    (h : Γ ⊢[PRAAx] neg (inst2 eB p q ≐ zero))
    (t : Γ ⊢[PRAAx] inst2 eB p (step k q) ≐ zero) (ih : Γ ⊢[PRAAx] agreement p q k) :
    Γ ⊢[PRAAx] agreement (succ p) q k := by
  have hd := order_positive k hq
  have z := mobius_skip hd t
  have a := divisor_data h
  have b := prime_of_isP a.andE₁
  have e := val_eq_succ_pred_of_dvd b.andE₁ (Common.pos_of_one_le hq) a.andE₂
  have f := local_full hq b e (skip_val hd t a.andE₁)
  unfold agreement
  dsimp only
  ipra_rw [trace_take k hq h,size_take hq h,size_skip t,z.andE₁,z.andE₂,f]
    using [subst_ratio,subst_qmul]
  exact ratio_keep _ ih

theorem agreement_flip (hq : Γ ⊢[PRAAx] le one q)
    (h : Γ ⊢[PRAAx] neg (inst2 eB p q ≐ zero))
    (t : Γ ⊢[PRAAx] neg (inst2 eB p (step k q) ≐ zero))
    (v : Γ ⊢[PRAAx] val p (step k q) ≐ one) (ih : Γ ⊢[PRAAx] agreement p q k) :
    Γ ⊢[PRAAx] agreement (succ p) q k := by
  have a := divisor_data h
  have b := prime_of_isP a.andE₁
  have e := val_eq_succ_pred_of_dvd b.andE₁ (Common.pos_of_one_le hq) a.andE₂
  have z := mobius_flip a.andE₁ v
  have f := local_single hq b e v
  have y : Γ ⊢[PRAAx] pw p (pred (val p (step k q)))*pred p ≐ pred p := by
    ipra_rw [v,pred_succ,pw_zero,one_mul]
  unfold agreement
  dsimp only
  ipra_rw [trace_take k hq h,size_take hq h,size_take (order_positive k hq) t,
    z.andE₁,z.andE₂,f,y] using [subst_ratio,subst_qmul]
  exact ratio_flip _ _ ih

theorem agreement_square (hq : Γ ⊢[PRAAx] le one q)
    (h : Γ ⊢[PRAAx] neg (inst2 eB p q ≐ zero))
    (v : Γ ⊢[PRAAx] le two (val p (step k q))) :
    Γ ⊢[PRAAx] agreement (succ p) q k := by
  have a := divisor_data h
  have b := prime_of_isP a.andE₁
  have e := val_eq_succ_pred_of_dvd b.andE₁ (Common.pos_of_one_le hq) a.andE₂
  have z := mobius_vanish a.andE₁ v
  have f := local_square hq b e v
  unfold agreement
  dsimp only
  ipra_rw [trace_take k hq h,z.andE₁,z.andE₂,f] using [subst_ratio,subst_qmul]
  exact ratio_zero _ _ _

theorem agreement_next (hq : Γ ⊢[PRAAx] le one q) (ih : Γ ⊢[PRAAx] agreement p q k) :
    Γ ⊢[PRAAx] agreement (succ p) q k := by
  ipra_rcases eq_or_ne (inst2 eB p q) zero as h | h with [hq,ih]
  · exact agreement_skip hq h ih
  ipra_rcases eq_or_ne (inst2 eB p (step k q)) zero as t | t with [hq,h,ih]
  · exact agreement_full hq h t ih
  have u := divisor_data t
  have w := Common.one_le_of_pos (val_eq_succ_pred_of_dvd (prime_of_isP u.andE₁).andE₁
    (Common.pos_of_one_le (order_positive k hq)) u.andE₂)
  ipra_rcases lt_or_eq_of_le w as v | v with [hq,h,t,ih]
  · exact agreement_square hq h v
  · exact agreement_flip hq h t v.eqSymm ih

#print axioms agreement_next

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborCyclotomic
