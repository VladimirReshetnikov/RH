import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitColumn

/-! Use finite Fubini on the natural Möbius sums. The computed sum over the units is the signed Ramanujan integer modulo p², at every frequency. -/

set_option autoImplicit false
set_option maxHeartbeats 235000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitChart

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)} {p q i j k x y : PTm n}

open JacobiCoprimeMobius (coefficient subst_coefficient divisorBody divisor_at mask_expansion)
open TerminalVacuumRamanujanTrace (mobius coefficient_zero_index coefficient_nondivisor part part_at contribution)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (eq_of_dvd')
open LeanProofs.IPRA.DiophantineNumberTheory.ModularCertificate (rem_add_congr)
open LeanProofs.IPRA.Foundations.ChineseRemainder (rem_mul_congr_both)
variable {d : PTm n}

open LeanProofs.IPRA.DiophantineNumberTheory.ModularCertificate (sum_congr_mod)

theorem row_total (x k : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] ap2 (sumF (oB (grid true))) k (pairT (succ q) (pairT q x)) ≐
      ap2 (sumF (oB (grid false))) k (pairT (succ q) (pairT q x)) +
        ap2 (sumF unitBody) k (pairT q x) := by
  ipra_induct k
  · ipra_rw [sum_zero,sum_zero,sum_zero,zero_add]
  · ipra_step [ih] with [hq]
    ipra_rw [sum_succ',sum_succ',sum_succ',row_sum _ _ hq,ih]
    ipra_ring

theorem channel (b : Bool) (k : PTm n)
    (hp : Γ ⊢[PRAAx] Primes.prime p) (hq : Γ ⊢[PRAAx] le one q)
    (ap : Γ ⊢[PRAAx] rem p q ≐ one) :
    Γ ⊢[PRAAx] rem (ap2 (sumF (oB (grid b))) q (pairT (succ q) (pairT q (wave p q k)))) (p*p) ≐
      rem (part b q k) (p*p) := by
  have u := le_trans Common.one_le_two hp.andE₁
  refine (congrAp2 remF (fubini _ _ _ _) (.eqRefl _)).eqTrans
    (sum_congr_mod _ (TerminalVacuumRamanujanTrace.partBody b)
      (Common.pos_of_one_le (Common.one_le_mul p p u u)) ?_)
  ipra_enter [_h] with [hp,hq,ap] using [Fermat.subst_prime,subst_wave]
  exact column_sum b _ _ hp hq ap

theorem trace_mod (k : PTm n)
    (hp : Γ ⊢[PRAAx] Primes.prime p) (hq : Γ ⊢[PRAAx] le one q)
    (ap : Γ ⊢[PRAAx] rem p q ≐ one) :
    Γ ⊢[PRAAx] rem (part true q k) (p*p) ≐
      rem (part false q k + trace q (wave p q k)) (p*p) := by
  have u := le_trans Common.one_le_two hp.andE₁
  exact (channel true k hp hq ap).eqSymm.eqTrans
    ((congrAp2 remF (row_total (wave p q k) q hq) (.eqRefl _)).eqTrans
      (rem_add_congr (Common.pos_of_one_le (Common.one_le_mul p p u u))
        (channel false k hp hq ap) (.eqRefl _)))

#print axioms trace_mod

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitChart
