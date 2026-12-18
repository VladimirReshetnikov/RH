import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexScheduledAllowance
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexVolumeTests

/-! # The scheduled local tests with two computed scalar ratios

The two price inequalities read only the initial lists. Check the
addresses once on those lists. The local tests for the quotient
coefficients then follow, even though the actual determinant calculation
uses the larger list with both ratios and the selected basis appended. -/

set_option autoImplicit false
set_option maxHeartbeats 940000
set_option maxRecDepth 16500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex

open_ipra
open PrimeRemainderPairedSourceConfiguration (Inputs)
open SignedGammaWindowSelection.Grid (scalarAt)
open TerminalIndexStack.BasisExponents (gammaTop unitBottom volumeTop gammaRange primaryRanges
  primaryTests pool_of_primary)
open TerminalIndexStack.ThetaCosts (atExceptions)
open TerminalLatticeSample (fieldInput)

variable {Γ : List (Fm PTm 1)}

namespace OrbitWitness

variable (w : OrbitWitness) (S : Inputs) (t D J N : PTm 1)

def auxiliaryNumerator := gammaTop w.profile w.frame.cut (w.selectedRank S t D)
def unitDenominator := unitBottom w.profile

def volumeNumerator :=
  volumeTop w.profile w.frame.cut (w.selectedRank S t D) N
    (w.basisAllowance S t D) (w.readerPrice J) (w.blockPrice S t D)

def addressTests :=
  gammaRange w.profile w.frame.cut (w.selectedRank S t D) ⋏ primaryRanges w.profile w.frame.cut

def primaryAt :=
  w.atRatios S t D (w.auxiliaryNumerator S t D) w.unitDenominator
    (w.volumeNumerator S t D J N) w.unitDenominator
    (primaryTests w.profile w.frame.cut (w.selectedRank S t D) (var 0) (var 1)
      (w.basisAllowance S t D) (w.readerPrice J) (w.blockPrice S t D))

private theorem read_range {Δ : List (Fm PTm 2)} {H : Fm PTm 1}
    (h : Δ ⊢[PRAAx] H.shift) : Δ ⊢[PRAAx] H.subst (fun _ => var 1) := by
  have e : (fun _ : Fin 1 => (var 1 : PTm 2)) = fun i => var i.succ := by
    funext i
    fin_cases i
    rfl
  rw [e]
  exact h

private theorem degree_at {Δ : List (Fm PTm 2)} {m : PTm 1}
    (h : Δ ⊢[PRAAx] le one (Syn.shift m)) :
    Δ ⊢[PRAAx] le one (scalarAt m (var 1)) := by
  rw [show (var 1 : PTm 2) = Syn.shift (var 0 : PTm 1) from rfl,TerminalWeightedWitness.read]
  exact h

theorem scheduled_of_primary
    (field : Γ ⊢[PRAAx] fieldInput w.profile w.frame.cut (w.selectedRank S t D))
    (addr : Γ ⊢[PRAAx] w.addressTests S t D)
    (src : Γ ⊢[PRAAx] w.primaryAt S t D J N) :
    Γ ⊢[PRAAx] w.scheduledTests S t D (w.auxiliaryNumerator S t D) w.unitDenominator
      (w.volumeNumerator S t D J N) w.unitDenominator J := by
  have hm : Γ ⊢[PRAAx] le one w.profile.degree := field.andE₁
  have modp := fixed_modulus w.profile w.frame.cut (w.selectedRank S t D) field
  unfold scheduledTests atRatios atExceptions
  ipra_enter [hi,hp,bad] with [hm]
  refine pool_of_primary w.profile w.frame.cut (w.selectedRank S t D) N
    (w.basisAllowance S t D) (w.readerPrice J) (w.blockPrice S t D) (w.selectedBasis S t D) hp ?_
    (modp.allOpen.wk.wk.wk.impE hp) (read_range addr.andE₁.shift.wk.wk.wk)
    (read_range addr.andE₂.shift.wk.wk.wk) (((src.allOpen.wk.wk.wk.impE hi).impE hp).impE bad)
  exact degree_at hm

#print axioms scheduled_of_primary

end OrbitWitness

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex
