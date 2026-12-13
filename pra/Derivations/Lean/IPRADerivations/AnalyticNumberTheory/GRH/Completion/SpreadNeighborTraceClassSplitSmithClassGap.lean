import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithClassOverlap

/-! A single unmatched class forces a definite deficit in the
overlap. Thus a one-sided inclusion together with the numerical
mass inequality in the other direction implies full coverage. -/

set_option autoImplicit false
set_option maxHeartbeats 380000
set_option maxRecDepth 6500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p q i : PTm n}

theorem cell_gap (s e j : PTm n) (m : Γ ⊢[PRAAx] le (classCount s e q) (mate s e p q i)) :
    Γ ⊢[PRAAx] le (contribution s e p q j + eqb i j * price s e p q i) (price s e p q j) := by
  ipra_cases (eq_or_ne i j) as [d,b] with [m]
  · ipra_rw [eqb_of_eq d,one_mul,← d] using [subst_contribution,subst_price]
    ipra_rw [contribution_miss s e m,zero_add]
    exact le_refl _
  · ipra_rw [eqb_of_ne b,zero_mul,add_zero]
    exact contribution_le _ _ _ _ _

theorem overlap_gap (s e : PTm n) (hi : Γ ⊢[PRAAx] lt i (classCount s e p))
    (m : Γ ⊢[PRAAx] le (classCount s e q) (mate s e p q i)) :
    Γ ⊢[PRAAx] le (overlap s e p q + price s e p q i) (mass s e p * common s e q) := by
  have a := sum_delta (var 1) (x := price s e p q i) hi
  rw [show ∀ (u x : PTm n), inst2 (var 1 : PTm 2) u x = x by simp [inst2]] at a
  refine le_congr (congrAdd (.eqRefl _) a) (.eqRefl _) ?_
  unfold overlap mass
  ipra_sum_lin on (classCount s e p) [_hj] with [m] using [subst_classCount,subst_matchData,
    subst_common,subst_data,subst_price,subst_mate]
  rw [inst2_dB,show ∀ (u x : PTm (n+1)), inst2 (var 1 : PTm 2) u x = x by simp [inst2]]
  ipra_rw [fst_pair,snd_pair]
  exact cell_gap _ _ _ m

variable (s e : PTm n) (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] prime q)
include hp hq

theorem overlap_strict (hi : Γ ⊢[PRAAx] lt i (classCount s e p))
    (m : Γ ⊢[PRAAx] le (classCount s e q) (mate s e p q i)) :
    Γ ⊢[PRAAx] lt (overlap s e p q) (mass s e p * common s e q) := by
  have z := Common.one_le_mul _ _ (weight_positive s e hp hi) (common_positive s e hq)
  exact le_trans (le_congr (by ipra_ring) (.eqRefl _)
    (Common.add_le_add (le_refl (overlap s e p q)) z)) (overlap_gap s e hi m)

theorem included_of_overlap
    (h : Γ ⊢[PRAAx] le (mass s e p * common s e q) (overlap s e p q)) :
    Γ ⊢[PRAAx] included s e p q := by
  ipra_enter [hi] with [hp,hq,h] using [subst_prime,subst_classCount,subst_mate,subst_mass,
    subst_common,subst_overlap]
  refine .orE (lt_or_le _ _) Prf.hyp0 ?_
  exact .botE _ (lt_irrefl _ _ (le_trans (overlap_strict _ _ hp.wk hq.wk hi.wk Prf.hyp0) h.wk))

theorem included_of_mass (g : Γ ⊢[PRAAx] included s e q p)
    (h : Γ ⊢[PRAAx] le (mass s e p * common s e q) (mass s e q * common s e p)) :
    Γ ⊢[PRAAx] included s e p q :=
  included_of_overlap s e hp hq (le_congr (.eqRefl _)
    ((overlap_full s e g).eqSymm.eqTrans (overlap_balance s e hq hp)) h)

#print axioms cell_gap
#print axioms overlap_gap
#print axioms overlap_strict
#print axioms included_of_overlap
#print axioms included_of_mass

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith
