import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryInvolutionLocalSupport
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalWeightedChoice

/-! Select the source-column test at any subset of exceptional
primes and retain the original local proof at all other primes.
Replace only the two global correction packets and the local basis.
In particular, the signed gamma and volume prices do not change. -/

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
open TerminalTraceGenerator (regular subst_regular)
open TerminalTraceOne (units)
open TerminalWeightedPair (basis support choose)

variable {Γ : List (Fm PTm 1)} (g : IndexProgram)
  (S : PrimeRemainderPairedSourceConfiguration.Inputs) (t : PTm 1) (mask : PTm 2) (δ : ZB)

def paired : IndexProgram :=
  {g with traces := units g.traces, basis := TerminalWeightedPair.basis g.traces mask g.basis}

def pairCases :=
  let b := g.paired mask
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
    TerminalWeightedPair.support b.traces s b.power (b.translatesAt S t) b.orbitSize r b.gamma b.volume mask g.basis δ p x)

theorem prime_cases_of_pair (hm : Γ ⊢[PRAAx] le one g.traces.degree)
    (hr : Γ ⊢[PRAAx] le (((g.paired mask).program S t).seed.rank S t) g.traces.columns)
    (rank : Γ ⊢[PRAAx] regular g.traces.generator g.traces.degree)
    (cases : Γ ⊢[PRAAx] g.pairCases S t mask δ) :
    Γ ⊢[PRAAx] (g.paired mask).primeCases S t := by
  let b := g.paired mask
  let r := (b.program S t).seed.rank S t
  let y : PTm 1 := var 0
  have h₁ : Γ ⊢[PRAAx] le one (scalarAt g.traces.degree y) := by rw [at_variable]; exact hm
  have h₂ : Γ ⊢[PRAAx] le (scalarAt r y) (scalarAt g.traces.columns y) := by
    rw [at_variable,at_variable]
    exact hr
  have h₃ : Γ ⊢[PRAAx] regular (scalarAt g.traces.generator y) (scalarAt g.traces.degree y) := by
    rw [at_variable,at_variable]
    exact rank
  dsimp only [primeCases]
  ipra_enter [inside,hp,bad,kind] with [h₁,h₂,h₃] using [subst_scalarAt,subst_regular]
  have a := (((cases.allOpen.wk.wk.wk.wk.impE inside).impE hp).impE bad).impE kind
  exact TerminalWeightedPair.choose b.traces (b.sourceData S t) b.power (b.translatesAt S t) b.orbitSize r b.gamma b.volume
    mask g.basis δ _ _ rfl rfl hp h₁ h₂ h₃ a

#print axioms prime_cases_of_pair

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.IndexProgram
