import IPRADerivations.AnalyticNumberTheory.GRH.Completion.NearRowsCongruence
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalSmoothedMesh
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Products.TerminalGainCofinalSource

/-! Identify the gain's smoothed sums with the paired source at the
selected cutoffs after changing only the arithmetic log clocks. -/

set_option autoImplicit false
set_option maxHeartbeats 700000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainCofinalObservations

open_ipra
open PrimeRemainderPairedSourceConfiguration (Inputs originalSource)
open PrimeRemainderPairedNearBound (nearSource)
open PrimeRemainderWindowIntegerSmoothing (atCutoff at_cutoff_field at_cutoff_value)
open PrimeRemainderCofinalNearScale (atNear)
open PrimeRemainderHarmonicBound (SmoothingData smoothedNumerator)
open SignedGammaWindowSelection.Grid (scalarAt)
open TerminalGainCofinalSource (data)
open TerminalGainClassSmooth (smoothing)
open TerminalSmoothedMesh (withMesh)

variable {Γ : List (Fm PTm 1)}

/-- The near gain observes exactly the left near source at the new
log clocks. -/
theorem near (s : Inputs) (x t B P M L : PTm 1) :
    let y : PTm 1 := var 0
    let z := data s x t B P
    let f := nearSource (atNear s x t) x
    Γ ⊢[PRAAx] smoothedNumerator (smoothing true true z M L) y ≐
      smoothedNumerator (withMesh f M L) y := by
  intro y z f
  exact .eqRefl _

private theorem far_at_cutoff (f g : SmoothingData) (N : PTm 1)
    (hd : f.twist = g.twist) (hq : f.modulus = g.modulus) (hN : f.cutoff = N)
    (hm : f.mesh = g.mesh) (hL : f.horizon = g.horizon) :
    let y : PTm 1 := var 0
    Γ ⊢[PRAAx] smoothedNumerator f y ≐ smoothedNumerator (atCutoff g) (pairT N y) := by
  intro y
  refine NearRowsCongruence.smoothed_numerator_congr f (atCutoff g) y (pairT N y) ?_ ?_ ?_ ?_ ?_
  · rw [hd]; exact (at_cutoff_field g.twist N y).eqSymm
  · rw [hq]; exact (at_cutoff_field g.modulus N y).eqSymm
  · rw [hN]
    have atVariable : scalarAt N y = N := by
      have η : (fun _ : Fin 1 => y) = var := by
        funext i
        fin_cases i
        rfl
      simp only [scalarAt,η,Syn.subst_id]
    rw [atVariable]
    exact (at_cutoff_value g N y).eqSymm
  · rw [hm]; exact (at_cutoff_field g.mesh N y).eqSymm
  · rw [hL]; exact (at_cutoff_field g.horizon N y).eqSymm

/-- The class-one far gain observes the exact packed cutoff of the
left source at the chosen log clocks. -/
theorem far_left (s : Inputs) (x t B P M L : PTm 1) :
    let y : PTm 1 := var 0
    let z := data s x t B P
    let f := (originalSource (atNear s x t) s.leftModulus).arithmetic
    Γ ⊢[PRAAx] smoothedNumerator (smoothing true false z M L) y ≐
      smoothedNumerator (atCutoff (withMesh f M L)) (pairT z.far y) :=
  far_at_cutoff _ _ _ rfl rfl rfl rfl rfl

/-- The unrestricted far gain observes the exact packed cutoff of
the right source when that source has modulus one. -/
theorem far_right (s : Inputs) (x t B P M L : PTm 1) (right : s.rightModulus = one) :
    let y : PTm 1 := var 0
    let z := data s x t B P
    let f := (originalSource (atNear s x t) s.rightModulus).arithmetic
    Γ ⊢[PRAAx] smoothedNumerator (smoothing false false z M L) y ≐
      smoothedNumerator (atCutoff (withMesh f M L)) (pairT z.far y) :=
  far_at_cutoff _ _ _ rfl right.symm rfl rfl rfl

#print axioms near
#print axioms far_left
#print axioms far_right

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainCofinalObservations
