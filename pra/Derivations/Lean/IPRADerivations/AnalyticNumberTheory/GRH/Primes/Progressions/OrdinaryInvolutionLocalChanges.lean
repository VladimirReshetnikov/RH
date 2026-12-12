import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryInvolutionLocalSupport
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexChoice

/-! On each exceptional prime choose a lattice basis or the two
changed blocks with separately charged inverse determinants. Neither
the global correction packets nor the cofinal prices are changed. -/

set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 6800

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.IndexProgram

open_ipra
open Primes (prime)
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)
open TerminalGainPrice (at_variable)
open TerminalStandardBasis (simple)
open TerminalStandardCutoff (clean)
open TerminalIndexSplit (Tables)

variable {Γ : List (Fm PTm 1)} (g : IndexProgram)
  (S : PrimeRemainderPairedSourceConfiguration.Inputs) (t : PTm 1) (w : Tables)

def withChanges : IndexProgram :=
  {g with basis := TerminalWeightedPair.basis g.traces w.mask g.basis}

def changedCases :=
  let b := g.withChanges w
  let a := (b.program S t).seed
  let r := a.rank S t
  let z := a.chart S t
  let s := b.sourceData S t
  let x := Syn.shift (var 0 : PTm 1)
  let p := var 0
  Fm.all (lt p (Syn.shift (z.extent s)) ⟶ prime p ⟶
    neg (simple s b.power (b.translatesAt S t) b.orbitSize r z.auxiliary b.gamma b.volume
      p x (scalarAt z.A x) (scalarAt z.degree x)) ⟶
    (lt p (scalarAt s.far x) ⋎ neg (clean r b.gamma b.volume (b.traces.field r) p x)) ⟶
    w.support b.traces s b.power (b.translatesAt S t) b.orbitSize r b.gamma b.volume g.basis p x)

theorem prime_cases_of_changes (hm : Γ ⊢[PRAAx] le one g.traces.degree)
    (hr : Γ ⊢[PRAAx] le (((g.withChanges w).program S t).seed.rank S t) g.traces.columns)
    (cases : Γ ⊢[PRAAx] g.changedCases S t w) :
    Γ ⊢[PRAAx] (g.withChanges w).primeCases S t := by
  let b := g.withChanges w
  let r := (b.program S t).seed.rank S t
  let y : PTm 1 := var 0
  have h₁ : Γ ⊢[PRAAx] le one (scalarAt g.traces.degree y) := by rw [at_variable]; exact hm
  have h₂ : Γ ⊢[PRAAx] le (scalarAt r y) (scalarAt g.traces.columns y) := by
    rw [at_variable,at_variable]
    exact hr
  dsimp only [primeCases]
  ipra_enter [inside,hp,bad,kind] with [h₁,h₂] using [subst_scalarAt]
  have a := (((cases.allOpen.wk.wk.wk.wk.impE inside).impE hp).impE bad).impE kind
  exact w.choose b.traces (b.sourceData S t) b.power (b.translatesAt S t) b.orbitSize r b.gamma b.volume
    g.basis _ _ hp h₁ h₂ a

#print axioms prime_cases_of_changes

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.IndexProgram
