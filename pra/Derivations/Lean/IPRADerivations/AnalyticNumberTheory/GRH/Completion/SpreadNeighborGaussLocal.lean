import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborGaussRecovery

/-! The local channel test for the ordinary square shell. The only
estimates on a phase table here are finite scalar tests below q.
The geometric input is an injection of the radical of the actual
polar pairing into q^r codes. No inverse program, chosen directions
or complete-box sums are required from the caller. -/

set_option autoImplicit false
set_option maxHeartbeats 170000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSeries.System

open_ipra
variable {n : ℕ} {Γ : List (Fm PTm n)}

def model (A : System) (Z : Panel) (K L : PTm 1) : Model :=
  shiftedModel (A.samples Z) A.flag K A.f L A.d A.q

theorem local_test (A : System) (Z : Panel) (U F G : PTm 2) (K L : PTm 1) (x r : PTm n) :
    let q := inst1 A.q x
    let f := inst1 A.f x
    let d := inst1 A.d x
    let k := inst1 K x
    let b := inst1 L x
    let W := pointScale k f b d q
    (Γ ⊢[PRAAx] le two q) →
    (Γ ⊢[PRAAx] le q (succ k)) →
    (Γ ⊢[PRAAx] le (r+(two*f+num 7)) d) →
    (Γ ⊢[PRAAx] A.separates U (pw q r) x) →
    (Γ ⊢[PRAAx] cycles F G q W (b*W) x) →
    (Γ ⊢[PRAAx] tableFit Z F G q (b*W) x) →
    (Γ ⊢[PRAAx] (A.model Z K L).tests (pw q (f+num 3)) (common k f b d) x) := by
  intro q f d k b W hq cut gap sep means cells
  have hd : Γ ⊢[PRAAx] le one d := by ipra_le! with [gap]
  have hn : Γ ⊢[PRAAx] le two (A.size x) := le_trans hq (le_base_pw hd)
  have cover := A.covers_of_separation U _ _ hn sep
  have h := A.affine_of_cycles (A.samples Z) F G W (b*W) x hq means (A.fit_of_table Z F G _ _ hq cells)
  have e : Γ ⊢[PRAAx] A.size x*(b*W) ≐ A.size x*b*W := by ipra_ring
  ipra_rw [e] at h using [subst_affine]
  exact shifted_test _ _ U (A.decoder U) (A.lookup F) (A.lookup G) K A.f L A.d A.q x r
    hq cut gap cover h

#print axioms local_test

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSeries.System
