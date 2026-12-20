import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborGaussBalance
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborGaussProjection

/-! A complete local test using the actual rounded sample table.
On a retained frequency only the dimension and an injection of the
polar radical are needed. No estimates on sampled roots remain. -/

set_option autoImplicit false
set_option maxHeartbeats 250000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSeries.System

open_ipra
open LeanProofs.IPRA.Analysis
open SpreadNeighborTable (panel fits all_cycles)
variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem scale_positive (k f d q : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (cut : Γ ⊢[PRAAx] le q (succ k)) :
    Γ ⊢[PRAAx] le one (pointScale k f (num 11) d q) := by
  have h := pw_one_le hq (f+num 3)
  refine le_trans ?_ (scale_paid k f (num 11) d q hq cut).andE₁
  exact Common.one_le_mul _ _ (Common.one_le_mul _ _ (Common.one_le_mul _ _
    (by ipra_le!) h) h) (by ipra_le!)

def sampled (A : System) (K W : PTm 1) := A.model (panel A.q W) K (num 11)

theorem sampled_test (A : System) (K W : PTm 1) (U : PTm 2) (r x : PTm n) :
    let q := inst1 A.q x
    let f := inst1 A.f x
    let d := inst1 A.d x
    let k := inst1 K x
    (Γ ⊢[PRAAx] le two q) →
    (Γ ⊢[PRAAx] le q (succ k)) →
    (Γ ⊢[PRAAx] le (r+(two*f+num 7)) d) →
    (Γ ⊢[PRAAx] A.separates U (pw q r) x) →
    (Γ ⊢[PRAAx] inst1 W x ≐ pointScale k f (num 11) d q) →
    (Γ ⊢[PRAAx] (A.sampled K W).tests (pw q (f+num 3)) (common k f (num 11) d) x) := by
  intro q f d k hq cut gap sep e
  have p := le_trans Common.one_le_two hq
  have w := le_congr (.eqRefl _) e.eqSymm (scale_positive k f d q p cut)
  have u := all_cycles A.q W x hq w
  have v := fits A.q W x p w
  ipra_rw [e] at u using [subst_cycles]
  ipra_rw [e] at v using [subst_tableFit]
  have h := A.local_test (panel A.q W) U (SpreadNeighborTable.positive A.q W)
    (SpreadNeighborTable.negative W) K (num 11) x r hq cut gap sep
  rw [show inst1 (num 11) x = num 11 from PTm.subst_num _ _] at h
  exact h u v

#print axioms sampled_test

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSeries.System
