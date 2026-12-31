import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGeneratorSchedule

/-! # One set of generator samples for both precisions

The common generator check uses precision D. A stronger check
at E also covers the multiplication by coefficients of size G
when E ≥ G·D. Weakening the distance bound leaves the signed
rounded samples unchanged. -/

set_option autoImplicit false
set_option maxHeartbeats 560000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGeneratorSchedule

open_ipra
open LeanProofs.IPRA.Analysis.GaussianRationalDistanceOrder (distance_radius_mono_den)
open TerminalGeneratorHankel (close)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A m H Q D E G : PTm n}

theorem reduce_precision (hd : Γ ⊢[PRAAx] le one D) (cost : Γ ⊢[PRAAx] le D E)
    (g : Γ ⊢[PRAAx] traces A m H Q E) :
    Γ ⊢[PRAAx] traces A m H Q D := by
  unfold traces at g
  ipra_rcases g as ⟨len,hH,hQ,cap,sep,samples⟩
  refine .andI len (.andI hH (.andI hQ (.andI cap (.andI sep ?_))))
  unfold close
  ipra_enter [hi] with [hd,cost]
  exact distance_radius_mono_den hd cost (samples.allOpen.wk.impE hi)

theorem scaled_precision (hd : Γ ⊢[PRAAx] lt two D) (hg : Γ ⊢[PRAAx] le one G)
    (cost : Γ ⊢[PRAAx] le (G*D) E) (g : Γ ⊢[PRAAx] traces A m H Q E) :
    Γ ⊢[PRAAx] traces A m H Q D ⋏ close A m E := by
  have pay := le_trans (le_congr (one_mul D) (.eqRefl _) (mul_le_mul_right D hg)) cost
  exact .andI (reduce_precision (le_trans Common.one_le_two (le_of_lt hd)) pay g)
    g.andE₂.andE₂.andE₂.andE₂.andE₂

#print axioms reduce_precision
#print axioms scaled_precision

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGeneratorSchedule
