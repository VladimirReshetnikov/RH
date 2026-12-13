import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSieve

/-! Each divisor column reduces to a single geometric series by reindexing the multiples. Retain the zero and nondivisor masks in the executable sum. -/

set_option autoImplicit false
set_option maxHeartbeats 240000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitChart

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)} {p q i j k x y : PTm n}

open JacobiCoprimeMobius (coefficient subst_coefficient divisorBody divisor_at mask_expansion)
open TerminalVacuumRamanujanTrace (mobius coefficient_zero_index coefficient_nondivisor part part_at contribution)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (eq_of_dvd')
open LeanProofs.IPRA.DiophantineNumberTheory.ModularCertificate (rem_add_congr)
open LeanProofs.IPRA.Foundations.ChineseRemainder (rem_mul_congr_both)
variable {d : PTm n}

open TerminalVacuumRamanujanCycle (fitting_divisor)

theorem multiple_at (b : Bool) (q x i d : PTm n) :
    Γ ⊢[PRAAx] inst2 (colB (grid b)) i (pairT d (pairT q x)) ≐
      coefficient (mobius b) q d * inst3 (Totient.Multiples.rB powers) i d (pw x d) := by
  refine (column_at _ _ _ _ _).eqTrans ?_
  rw [Totient.Multiples.inst3_rB]
  have r : inst2 powers (quo i d) (pw x d) = pw (pw x d) (quo i d) := by simp [powers,inst2,pw]
  rw [r]
  unfold entry
  ipra_cases (zero_or_succ d) as [z,h]
  · ipra_rw [coefficient_zero_index b q d z]
    ipra_ring
  ipra_cases (eq_or_ne (rem i d) zero) as [a,c] with [h]
  · ipra_rw [pw_pow,← eq_of_dvd' h a]
    ipra_ring
  ipra_rw [eqb_of_ne c]
  ipra_ring

theorem column_prefix (b : Bool) (q x d k : PTm n) :
    Γ ⊢[PRAAx] ap2 (sumF (colB (grid b))) k (pairT d (pairT q x)) ≐
      coefficient (mobius b) q d * ap3 (sum2F (Totient.Multiples.rB powers)) k d (pw x d) := by
  ipra_induct k using [subst_ap3,subst_coefficient]
  · ipra_rw [sum_zero,sum2_zero,mul_zero]
  · ipra_step [ih] using [subst_ap3,subst_coefficient]
    ipra_rw [sum_succ',sum2_succ,multiple_at,ih]
    ipra_ring

theorem active_column (k : PTm n)
    (hp : Γ ⊢[PRAAx] Primes.prime p) (hq : Γ ⊢[PRAAx] le one q)
    (ap : Γ ⊢[PRAAx] rem p q ≐ one) (hd : Γ ⊢[PRAAx] d ≐ succ (pred d))
    (h : Γ ⊢[PRAAx] rem q d ≐ zero) :
    Γ ⊢[PRAAx] rem (ap3 (sum2F (Totient.Multiples.rB powers)) q d (pw (wave p q k) d)) (p*p) ≐
      rem (TerminalVacuumRamanujanCycle.amount (quo q d) k) (p*p) := by
  have pos := Order.zero_lt_of_eq_succ hd
  have f := fitting_divisor q d hq pos h
  refine (congrAp2 remF (Totient.Multiples.reindex powers hd) (.eqRefl _)).eqTrans ?_
  unfold wave
  ipra_rw [Totient.Multiples.quo_exact hd h,pw_pow,mul_comm k d]
  exact divisor_cycle hp hq ap pos f.andE₁ f.andE₂.andE₂ k

theorem column_sum (b : Bool) (k d : PTm n)
    (hp : Γ ⊢[PRAAx] Primes.prime p) (hq : Γ ⊢[PRAAx] le one q)
    (ap : Γ ⊢[PRAAx] rem p q ≐ one) :
    Γ ⊢[PRAAx] rem (inst2 (pB (grid b)) d (pairT q (pairT q (wave p q k)))) (p*p) ≐
      rem (inst2 (TerminalVacuumRamanujanTrace.partBody b) d (pairT q k)) (p*p) := by
  ipra_rw [pB_at,column_prefix,part_at]
  unfold contribution
  ipra_cases (zero_or_succ d) as [z,h] with [hp,hq,ap]
  · ipra_rw [coefficient_zero_index b q d z,zero_mul,zero_mul]
  ipra_cases (eq_or_ne (rem q d) zero) as [a,c] with [hp,hq,ap,h]
  · have u := le_trans Common.one_le_two hp.andE₁
    exact rem_mul_congr_both (Common.pos_of_one_le (Common.one_le_mul p p u u))
      (.eqRefl _) (active_column k hp hq ap h a)
  ipra_rw [coefficient_nondivisor b q d c,zero_mul,zero_mul]

#print axioms column_sum

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitChart
