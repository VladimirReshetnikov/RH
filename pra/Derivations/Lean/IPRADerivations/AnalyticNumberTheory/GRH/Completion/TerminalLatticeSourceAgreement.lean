import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeCyclicGrid
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSourceShared

/-! The reordered grids give the same signed traces, Hankel matrix
and recovered polynomial as the original integral companion. In
particular the precision does not enter the local pivot horizon. -/

set_option autoImplicit false
set_option maxHeartbeats 410000
set_option maxRecDepth 7100

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSource

open_ipra
open LeanProofs.IPRA.Analysis
open TerminalTraceRecovery (hankel subst_hankel modulus nonsingular)
open TerminalTraceGenerator (powers subst_powers regular relation)
open TerminalLatticeCyclic (op moments normalized initial certified_model exact_moments
  same_readings stable literal_modulus subst_moments)
open TerminalLatticeBlocks (ascending)
open TerminalLatticeDescent (limit subst_limit)
open TerminalLatticeJoint (rectangle localTrace subst_localTrace width subst_width)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem observed_model (F m u : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (int : Γ ⊢[PRAAx] integers F m) (rank : Γ ⊢[PRAAx] TerminalEulerRank.test F m) :
    Γ ⊢[PRAAx] regular (observed F m u) m ⋏
      initial (op (ascending F m) m) m (powers (observed F m u) m) m := by
  have v := observed_data _ _ u hm rank
  ipra_rcases v as ⟨hb,h,sep,e⟩
  exact certified_model _ _ _ _ _ _ _ (le_refl _) hb (radius_one _ _)
    (TerminalGeneratorGap.positive _ (gap_positive _ _)) h sep (packet _ _ int) e

theorem observed_agreement (F m u : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (int : Γ ⊢[PRAAx] integers F m) (rank : Γ ⊢[PRAAx] TerminalEulerRank.test F m) :
    Γ ⊢[PRAAx] hankel (powers (observed F m u) m) m ≐ hankel (moments F m) m ⋏
      relation (observed F m u) m ≐ normalized F m := by
  have t := observed_model _ _ u hm int rank
  exact .andI (stable _ _ _ int t.andE₂).andE₁ (literal_modulus _ _ _ t.andE₁ t.andE₂)

theorem observed_limit (F m u p : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (int : Γ ⊢[PRAAx] integers F m) (rank : Γ ⊢[PRAAx] TerminalEulerRank.test F m) :
    Γ ⊢[PRAAx] limit p (hankel (powers (observed F m u) m) m) m ≐
      limit p (hankel (moments F m) m) m := by
  have e := (observed_agreement F m u hm int rank).andE₁
  ipra_rw [e] using [subst_limit]

#print axioms observed_model
#print axioms observed_agreement
#print axioms observed_limit

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSource
