import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateReading
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalMaximalContext

/-! The reading at rates as a member of a maximal consistent extension.
The four statements that `TerminalRateReading.reading_of_rates` uses
are members; so are the reading and the positivity of the denominator.
The exponent and the rate may depend on the extension.

This statement is kept apart from `TerminalRateReading`, which other
modules import, so that their imports do not change. -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateMember

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPositiveRationalLogarithm (source)
open GaussianRootSchedule (binaryLength)
open TerminalContext (Uses Consistent close)
open TerminalPlacePrice (mesh)
open TerminalPlaceSchedule (balance)
open TerminalRateReading (ceilingNum ceilingDen reading_of_rates)
open TerminalSignedHeight (reading)

variable {n : ℕ}

theorem reading_member {Ω : Set (Fm PTm n)} (max : Maximal Consistent Ω)
    (T C S m D A B : PTm n) (v b : ZT n)
    (hD : le one D ∈ Ω) (src : source A B ∈ Ω)
    (below : le (A*ceilingDen D v) (B*ceilingNum D v) ∈ Ω)
    (finite : balance T C S D (mesh T C m D) (mesh T C m D*C) v b ∈ Ω) :
    le one (pw B m) ∈ Ω ∧
      reading T C S m (pw A m) (pw B m) D (binaryLength (mesh T C m D)) b ∈ Ω := by
  let Δ : List (Fm PTm n) := [le one D, source A B, le (A*ceilingDen D v) (B*ceilingNum D v),
    balance T C S D (mesh T C m D) (mesh T C m D*C) v b]
  have use : Uses Ω Δ := by
    intro a ha
    simp only [Δ, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl <;> assumption
  have h : Δ ⊢[PRAAx] le one (pw B m) ⋏
      reading T C S m (pw A m) (pw B m) D (binaryLength (mesh T C m D)) b :=
    reading_of_rates T C S m D A B v b (.hyp (by simp [Δ])) (.hyp (by simp [Δ]))
      (.hyp (by simp [Δ])) (.hyp (by simp [Δ]))
  exact ⟨close max use h.andE₁, close max use h.andE₂⟩

#print axioms reading_member

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateMember
