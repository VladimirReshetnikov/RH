import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassRatio

/-! Compute a common prime-index prefix for the conductor and its
divisor. For the shorter list selection is still bounded by the
divisor itself. No comparison of the two filtered enumerations
or assumed simultaneous prime ordering is needed. -/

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

def traceAt (p q k : PTm n) := ramanujan primeList powerList (rank eB p q) q k zero
def sizeAt (p q : PTm n) := degree primeList powerList (rank eB p q) q

ipra_subst traceAt [subst_ramanujan,rank]
ipra_subst sizeAt [subst_degree,rank]

theorem active_bound (hq : Γ ⊢[PRAAx] le one q) (h : Γ ⊢[PRAAx] neg (inst2 eB p q ≐ zero)) :
    Γ ⊢[PRAAx] lt p (succ q) := by
  have u := divisor_data h
  exact Order.lt_succ_of_le (dvd_le' (Common.pos_of_two_le (prime_of_isP u.andE₁).andE₁) u.andE₂
    (Common.pos_of_one_le hq))

theorem size_skip (h : Γ ⊢[PRAAx] inst2 eB p q ≐ zero) :
    Γ ⊢[PRAAx] sizeAt (succ p) q ≐ sizeAt p q := by
  unfold sizeAt
  ipra_rw [skip_prime h] using [subst_degree]

theorem trace_skip (k : PTm n) (h : Γ ⊢[PRAAx] inst2 eB p q ≐ zero) :
    Γ ⊢[PRAAx] traceAt (succ p) q k ≐ traceAt p q k := by
  unfold traceAt
  ipra_rw [skip_prime h] using [subst_ramanujan]

theorem size_take (hq : Γ ⊢[PRAAx] le one q) (h : Γ ⊢[PRAAx] neg (inst2 eB p q ≐ zero)) :
    Γ ⊢[PRAAx] sizeAt (succ p) q ≐ sizeAt p q * (pw p (pred (val p q))*pred p) := by
  unfold sizeAt
  ipra_rw [take_prime h,degree_step] using [subst_degree]
  rw [power_read]
  ipra_rw [prime_at_rank (active_bound hq h) h] using [subst_val]

theorem trace_take (k : PTm n) (hq : Γ ⊢[PRAAx] le one q) (h : Γ ⊢[PRAAx] neg (inst2 eB p q ≐ zero)) :
    Γ ⊢[PRAAx] traceAt (succ p) q k ≐
      qmul (traceAt p q k) (ramanujanFactor p (pred (val p q)) k zero) := by
  have a := prime_at_rank (active_bound hq h) h
  have b := le_congr (.eqRefl _) a.eqSymm (prime_of_isP (divisor_data h).andE₁).andE₁
  unfold traceAt
  ipra_rw [take_prime h] using [subst_ramanujan]
  refine (ramanujan_succ primeList powerList (rank eB p q) q k zero b).eqTrans (qmul_congr (.eqRefl _) ?_)
  rw [power_read]
  ipra_rw [a] using [subst_val,subst_ramanujanFactor]

theorem skip_divisor (hd : Γ ⊢[PRAAx] le one d) (u : Γ ⊢[PRAAx] dvd d q)
    (h : Γ ⊢[PRAAx] inst2 eB p q ≐ zero) : Γ ⊢[PRAAx] inst2 eB p d ≐ zero := by
  rw [inst2_e] at h ⊢
  ipra_rcases eq_or_ne (rem d p) zero as v | v with [hd,u,h]
  · ipra_rcases isP_01 p as a | a with [hd,u,h,v]
    · exact mul_eq_zero_of_left a
    · have g := dvd_trans' (Common.pos_of_two_le (prime_of_isP a).andE₁) (Common.pos_of_one_le hd) v u
      exact (congrMul (.eqRefl _) ((eqb_of_eq v).eqTrans (eqb_of_eq g).eqSymm)).eqTrans h
  exact mul_eq_zero_of_right (eqb_of_ne v)

theorem size_final (hq : Γ ⊢[PRAAx] le one q) (hu : Γ ⊢[PRAAx] le q p) :
    Γ ⊢[PRAAx] sizeAt (succ p) q ≐ phi q := by
  have eq : Γ ⊢[PRAAx] p ≐ q+monus p q := eq_add_of_le hu
  ipra_rw [eq,← succ_add] using [subst_sizeAt]
  suffices ∀ (r : PTm n), Γ ⊢[PRAAx] sizeAt (succ q+r) q ≐ phi q from this _
  intro r
  ipra_binduct r using [subst_sizeAt,phi]
  · ipra_rw [add_zero] using [subst_sizeAt]
    exact degree_phi hq
  · ipra_step [ih] with [hq] using [subst_sizeAt,phi]
    ipra_rw [add_succ] using [subst_sizeAt]
    exact (size_skip (EulerProduct.e_far (Common.pos_of_one_le hq) _)).eqTrans ih

#print axioms size_final
#print axioms trace_take
#print axioms size_take

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborCyclotomic
