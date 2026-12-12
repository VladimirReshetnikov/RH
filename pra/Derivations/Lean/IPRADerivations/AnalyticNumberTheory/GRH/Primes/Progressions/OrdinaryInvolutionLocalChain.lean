import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryInvolutionLocalSupport
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeChart

/-! At the remaining primes on the actual chart one can use a chain
of local coordinates for the crossed Gram, gamma and volume factors.
The chosen degree, exponent and basis are those of the same index
program as in the ordinary endpoint. -/

set_option autoImplicit false
set_option maxHeartbeats 790000
set_option maxRecDepth 6800

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.IndexProgram

open_ipra
open NearRowsCofinal (cutoffCoordinate)
open PrimeRemainderCenterName (source)
open PrimeWindowSupplyCofinal (cutoffWithSupply)
open PrimeWindowTowerFinalSubstitution (supplyThreshold)
open Primes (prime)
open SignedGammaWindowSelection.Grid (scalarAt)
open TerminalLatticeChart (Programs packet field_shape paid)
open TerminalStandardBasis (simple)
open TerminalStandardCutoff (clean subst_shape)

variable {Γ : List (Fm PTm 1)} (g : IndexProgram)
  (S : PrimeRemainderPairedSourceConfiguration.Inputs) (t : PTm 1) (q : Programs)

def chainCases :=
  let a := (g.program S t).seed
  let r := a.rank S t
  let z := a.chart S t
  let s := g.sourceData S t
  let x := Syn.shift (var 0 : PTm 1)
  let p := var 0
  Fm.all (lt p (Syn.shift (z.extent s)) ⟶ prime p ⟶
    neg (simple s g.power (g.translatesAt S t) g.orbitSize r z.auxiliary g.gamma g.volume
      p x (scalarAt z.A x) (scalarAt z.degree x)) ⟶
    (lt p (scalarAt s.far x) ⋎ neg (clean r g.gamma g.volume (g.traces.field r) p x)) ⟶
    packet s g.power (g.translatesAt S t) g.orbitSize r g.gamma g.volume
      (g.traces.field r) q p x (inst2 g.basis p x))

theorem prime_cases_of_chain (hm : Γ ⊢[PRAAx] le one g.traces.degree)
    (cases : Γ ⊢[PRAAx] g.chainCases S t q) : Γ ⊢[PRAAx] g.primeCases S t := by
  let r := (g.program S t).seed.rank S t
  have f := field_shape (g.traces.field r) hm
  dsimp only [primeCases]
  ipra_enter [inside,hp,bad,kind] with [f] using [subst_shape]
  have a := (((cases.allOpen.wk.wk.wk.wk.impE inside).impE hp).impE bad).impE kind
  exact paid (g.sourceData S t) g.power (g.translatesAt S t) g.orbitSize r g.gamma g.volume
    (g.traces.field r) q _ _ _ hp f a

theorem exceptions_of_chain (left : S.leftModulus = num 18480)
    (sources : Γ ⊢[PRAAx] source S.leftModulus S.twist ⋏ source S.rightModulus S.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithSupply supplyThreshold S t) cutoffCoordinate)
    (hB : Γ ⊢[PRAAx] le one g.logScale) (hm : Γ ⊢[PRAAx] le one g.traces.degree)
    (cases : Γ ⊢[PRAAx] g.chainCases S t q) :
    Γ ⊢[PRAAx] g.localExceptions S t :=
  g.exceptions_of_cases S t left sources large hB hm (g.prime_cases_of_chain S t q hm cases)

#print axioms prime_cases_of_chain
#print axioms exceptions_of_chain

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.IndexProgram
