import IPRADerivations.Combinatorics.Multinomial.Predecessors
import IPRADerivations.Combinatorics.Multinomial.Pure
import IPRADerivations.Foundations.WeightedCounts

/-! # Weighted degrees of pure powers and decremented multi-indices -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.Combinatorics.Multinomial

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.KroneckerDegrees (decode)
open LeanProofs.IPRA.Foundations.KroneckerEncoding
open LeanProofs.IPRA.Foundations.WeightedCounts
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalFillingKronecker (subst_mergeCounts merged_counts_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem charge_decrease (C A B N v : PTm n)
    (hv : Γ ⊢[PRAAx] lt v N) (h : Γ ⊢[PRAAx] decreaseAt A B N v) :
    Γ ⊢[PRAAx] charge C B N + entry C v ≐ charge C A N := by
  have point := (charge_point C N v one hv).eqTrans (one_mul _)
  refine (congrAdd (.eqRefl _) point.eqSymm).eqTrans
    ((charge_merge C B (pointPowers N v one) N).eqSymm.eqTrans ?_)
  apply sum_congr_bounded
  ipra_enter [ht] with [h] using [subst_pairT,subst_pointPowers,subst_mergeCounts,subst_decreaseAt]
  refine (charge_at _ _ _).eqTrans
    (Prf.eqTrans ?_ (charge_at _ _ _).eqSymm)
  refine congrMul (.eqRefl _) ((merged_counts_at _ _ _ _ ht).eqTrans ?_)
  exact (congrAdd (.eqRefl _) ((point_powers_at _ _ _ _ ht).eqTrans (Common.mul_one_right _))).eqTrans
    (decrease_at _ _ _ _ _ h ht)

theorem lower_charge (C b j N v : PTm n) (hb : Γ ⊢[PRAAx] le one b)
    (hj : Γ ⊢[PRAAx] lt j (pw b N)) (hv : Γ ⊢[PRAAx] lt v N)
    (pos : Γ ⊢[PRAAx] le one (entry (decode b j N) v)) :
    Γ ⊢[PRAAx] charge C (decode b (monus j (pw b v)) N) N + entry C v ≐
      charge C (decode b j N) N :=
  charge_decrease _ _ _ _ _ hv (lower_decrease _ _ _ _ hb hj hv pos)

theorem pure_entry (A N q i k : PTm n)
    (h : Γ ⊢[PRAAx] pureAt A N q i) (hk : Γ ⊢[PRAAx] lt k N) :
    Γ ⊢[PRAAx] entry A k ≐ eqb i k * q := by
  ipra_cases (eq_or_ne k i) as [eq,ne] with [h,hk]
  · ipra_rw [eq,h.andE₂.andE₁,eqb_of_eq (.eqRefl i),one_mul] using [subst_entry]
  · ipra_rw [pure_other _ _ _ _ _ h hk ne,eqb_of_ne (Order.ne_symm ne),zero_mul]

theorem pure_charge (C A N q i : PTm n) (h : Γ ⊢[PRAAx] pureAt A N q i) :
    Γ ⊢[PRAAx] charge C A N ≐ q * entry C i := by
  apply sum_point _ _ _ _ _ h.andE₁
  ipra_enter [hk] with [h] using [subst_pairT,subst_pureAt,subst_entry]
  exact (charge_at _ _ _).eqTrans
    ((congrMul (.eqRefl _) (pure_entry _ _ _ _ _ h hk)).eqTrans (point_entry _ _ _ _))

#print axioms pure_entry
#print axioms pure_charge
#print axioms charge_decrease
#print axioms lower_charge

end LeanProofs.IPRA.Combinatorics.Multinomial
