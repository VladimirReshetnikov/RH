import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorBudgetPackedBound

/-! The residual cost uses only the multiplicities of the heights.
The two diagonal counts are still taken in the original column order. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorBudget

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open TerminalNullChoice (marked singletons singleton_at lowColumns low_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def coversHeights (V k K b : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift b) ⟶
    le (multiplicity (Syn.shift V) (Syn.shift k) (var 0)) (entry (Syn.shift K) (var 0)))
ipra_subst coversHeights [Syn.subst_shift,Syn.shift_subst]

theorem residual_sum_le {V k K b N : PTm n} (r : PTm n)
    (fit : Γ ⊢[PRAAx] bounded V k b) (wide : Γ ⊢[PRAAx] le b N)
    (hist : Γ ⊢[PRAAx] coversHeights V k K b) :
    Γ ⊢[PRAAx] le (localSum detBody (residuals r N) V k)
      (singletons zero K b + r * lowColumns K b) := by
  refine le_congr (regroup (residuals r N) V k b fit).eqSymm (.eqRefl _) ?_
  unfold singletons lowColumns
  ipra_sum_lin on b [hh] with [wide] using [subst_residuals]
  ipra_scope h sh Δ shifting [r]
  rw [low_at]
  ipra_rw [price_height,residual_at r' (lt_of_lt_of_le hh wide),singleton_at]
  unfold TerminalNullChoice.singleton
  ipra_rw [eqb_of_eq (.eqRefl zero)]
  exact le_congr (.eqRefl _) (by dsimp only [r',Syn.shift]; ipra_ring) (mul_le_mul_left _ (hist.allOpen.wk.impE hh))

theorem packed_total_le {W M H J r b V k K : PTm n}
    (prices : Γ ⊢[PRAAx] columnPrices W M H J r b)
    (ok : Γ ⊢[PRAAx] usableColumns M b V k)
    (hist : Γ ⊢[PRAAx] coversHeights V k K b) :
    Γ ⊢[PRAAx] le (marked M * packedRows V J r k + localSum chargeBody W V k)
      (marked H * packedRows V J r k + marked M * (singletons zero K b + r * lowColumns K b)) := by
  have fit : Γ ⊢[PRAAx] bounded V k b := by
    unfold bounded
    ipra_enter [hj]
    exact (ok.allOpen.wk.impE hj).andE₁
  exact le_trans (packed_sequence_le prices ok)
    (add_le_add_left _ (mul_le_mul_left _ (residual_sum_le r fit (le_refl b) hist)))

theorem packed_total_signed {W M H J r b V k K : PTm n}
    (prices : Γ ⊢[PRAAx] columnPrices W M H J r b)
    (ok : Γ ⊢[PRAAx] usableColumns M b V k)
    (hist : Γ ⊢[PRAAx] coversHeights V k K b) :
    Γ ⊢[PRAAx] zle (ZT.ofNat (localSum chargeBody W V k))
      (ZT.ofNat (marked H * packedRows V J r k) - ZT.ofNat (marked M * packedRows V J r k) +
        ZT.ofNat (marked M * (singletons zero K b + r * lowColumns K b))) := by
  ipra_zle sl (packed_total_le prices ok hist)

#print axioms residual_sum_le
#print axioms packed_total_le
#print axioms packed_total_signed

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorBudget
