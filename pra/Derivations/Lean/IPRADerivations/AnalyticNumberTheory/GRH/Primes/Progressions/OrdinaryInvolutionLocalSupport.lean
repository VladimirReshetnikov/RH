import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryInvolutionLocalEndpoint
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalStandardCutoff

/-! On the ordinary cofinal chart the input hypotheses of the
prime-support theorem follow from the actual source and log scale.
Keep the selector's negative guard in both branches, so no basis
needs to be provided where the standard one already works. -/

set_option autoImplicit false
set_option maxHeartbeats 990000
set_option maxRecDepth 6800

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.IndexProgram

open_ipra
open LeanProofs.IPRA.Analysis.GammaEulerMesh (factorial_positive)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_of_eq')
open NearRowsCofinal (cutoffCoordinate)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeWindowSupplyCofinal (cutoffWithSupply)
open PrimeWindowTowerFinalSubstitution (supplyThreshold)
open Primes (prime)
open SignedGammaWindowSelection.Grid (scalarAt)
open TerminalGainCofinalSource (cofinal_ready ready)
open TerminalGainPrice (at_variable)
open TerminalStandardBasis (simple localAt)
open TerminalStandardCutoff (support primes clean)
open TerminalStandardTail (valid)

variable {Γ : List (Fm PTm 1)} (g : IndexProgram)
  (S : PrimeRemainderPairedSourceConfiguration.Inputs) (t : PTm 1)

theorem source_valid (left : S.leftModulus = num 18480)
    (sources : Γ ⊢[PRAAx] source S.leftModulus S.twist ⋏ source S.rightModulus S.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithSupply supplyThreshold S t) cutoffCoordinate)
    (hB : Γ ⊢[PRAAx] le one g.logScale) :
    Γ ⊢[PRAAx] valid (g.sourceData S t) (var 0) := by
  let s := g.sourceData S t
  have places : Γ ⊢[PRAAx] le (cutoffWithPlaces S t) cutoffCoordinate :=
    le_trans (le_add_right _ _) (le_trans (le_add_right _ _) large)
  have three : Γ ⊢[PRAAx] le (num 3) S.leftModulus := by rw [left]; ipra_le!
  have four : Γ ⊢[PRAAx] dvd (two*two) S.leftModulus := by
    rw [left]
    exact dvd_of_eq' (w := num 4620) (Common.pos_of_one_le (by ipra_pos)) (by ipra_ring)
  have six : Γ ⊢[PRAAx] dvd (num 6) S.leftModulus := by
    rw [left]
    exact dvd_of_eq' (w := num 3080) (Common.succ_pos (num 5)) (by ipra_ring)
  have facts := cofinal_ready S cutoffCoordinate t g.logScale s.exceptionPrime
    sources.andE₁ sources.andE₂ places hB three four six
  unfold ready at facts
  ipra_rcases facts as ⟨_,_,_,hq,_,hx,hfar,hb,div,_⟩
  have hF : Γ ⊢[PRAAx] le one s.baseLogDen := factorial_positive _
  simp only [valid,at_variable]
  exact .andI (le_trans Common.one_le_two hq) (.andI hx (.andI hfar (.andI hb (.andI div hF))))

def primeCases :=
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
    localAt s g.power (g.translatesAt S t) g.orbitSize r z.auxiliary g.gamma g.volume z.A z.degree
      p x (inst2 g.basis p x))

theorem exceptions_of_cases (left : S.leftModulus = num 18480)
    (sources : Γ ⊢[PRAAx] source S.leftModulus S.twist ⋏ source S.rightModulus S.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithSupply supplyThreshold S t) cutoffCoordinate)
    (hB : Γ ⊢[PRAAx] le one g.logScale) (hm : Γ ⊢[PRAAx] le one g.traces.degree)
    (cases : Γ ⊢[PRAAx] g.primeCases S t) :
    Γ ⊢[PRAAx] g.localExceptions S t := by
  let r := (g.program S t).seed.rank S t
  have ok := g.source_valid S t left sources large hB
  have split := primes _ g.power (g.translatesAt S t) g.orbitSize r g.gamma g.volume
    (g.traces.field r) ok hm
  dsimp only [localExceptions,TerminalStandardBasis.exceptions]
  ipra_enter [inside,hp,bad]
  have kind := (split.allOpen.wk.wk.wk.impE hp).impE bad
  exact (((cases.allOpen.wk.wk.wk.impE inside).impE hp).impE bad).impE kind

#print axioms source_valid
#print axioms exceptions_of_cases

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.IndexProgram
