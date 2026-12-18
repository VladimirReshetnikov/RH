import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexUniformPrime

/-! # All local readings for the selected orbit

The reader gives a price for the inverse frame at every prime.
Outside the primary horizon no positive correction is needed. Inside,
the two signed prescriptions pay exactly the deficits. -/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex.OrbitWitness

open_ipra
open LeanProofs.IPRA.Analysis
open NearRowsCofinal (cutoffCoordinate)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open RationalLocalClearing.Readout (inverse_le)
open RationalMatrixAlgebra (matMul matEq identityMat subst_matMul subst_matEq subst_identityMat)
open SignedGammaWindowSelection.Grid (scalarAt)
open TerminalGainArchCofinal (level)
open TerminalGainCofinalSource (data)
open TerminalIndexStack (needed)
open TerminalIndexStack.BasisExponents (uniform_prime uniformTop corrected correction inverse)
open TerminalLatticeSample (fieldInput)
open TerminalStandardTail (valid subst_valid)

variable {Γ : List (Fm PTm 1)} (w : OrbitWitness) (S : Inputs) (t D J : PTm 1)

def uniformNumerator :=
  uniformTop w.profile w.frame.cut (w.selectedRank S t D) (w.basisAllowance S t D)
    (w.readerPrice J) (w.horizon S t D J)

def uniformMixed :=
  correction w.profile w.frame.cut (w.selectedRank S t D) (w.selectedBasis S t D)
    (w.basisAllowance S t D) (w.readerPrice J) (w.horizon S t D J)

def uniformReadings :=
  let a := data S cutoffCoordinate t w.M (level S cutoffCoordinate t D)
  let r := w.selectedRank S t D
  let f := corrected w.profile w.frame.cut r (w.selectedBasis S t D)
    (w.basisAllowance S t D) (w.readerPrice J) (w.horizon S t D J)
  readings a w.frame.power (w.scheduledSteps S t D) w.maps.width w.maps.width
    w.frame.gamma w.frame.volume f (w.selectedW S t D) w.maps.rows r (w.uniformMixed S t D J)

theorem uniform_readings
    (ok : Γ ⊢[PRAAx] valid (data S cutoffCoordinate t w.M (level S cutoffCoordinate t D)) (var 0))
    (field : Γ ⊢[PRAAx] fieldInput w.profile w.frame.cut (w.selectedRank S t D))
    (addr : Γ ⊢[PRAAx] w.addressTests S t D)
    (hh : Γ ⊢[PRAAx] le one w.profile.rows) (ht : Γ ⊢[PRAAx] le one w.maps.target)
    (hk : Γ ⊢[PRAAx] le one (w.selectedRank S t D))
    (hr : Γ ⊢[PRAAx] le (w.selectedRank S t D) w.profile.columns)
    (inv : Γ ⊢[PRAAx] matEq (matMul J w.maps.measurement w.maps.target w.maps.rows w.maps.target)
      (identityMat w.maps.target) w.maps.target w.maps.target)
    (orbit : Γ ⊢[PRAAx] w.orbitData S t D) :
    Γ ⊢[PRAAx] w.uniformReadings S t D J := by
  have hm : Γ ⊢[PRAAx] le one w.profile.degree := field.andE₁
  have modp := fixed_modulus w.profile w.frame.cut (w.selectedRank S t D) field
  have primes := orbit.andE₂.andE₂.andE₂
  unfold uniformReadings readings needed
  ipra_enter [hi,hp,bad] with [ok,hm,hh,ht,hk,hr,inv] using
    [subst_valid,subst_matMul,subst_matEq,subst_identityMat]
  have target := (primes.allOpen.wk.wk.wk.impE hp).andE₂.andE₁
  refine uniform_prime w.profile w.frame.cut (w.selectedRank S t D) (w.selectedBasis S t D)
    (w.basisAllowance S t D) (w.readerPrice J) (w.horizon S t D J) w.maps.measurement w.maps.rows
    (d := w.blockPrice S t D) hp hm (modp.allOpen.wk.wk.wk.impE hp) hh hk hr target
    addr.andE₁.shift.wk.wk.wk addr.andE₂.shift.wk.wk.wk ?_
    (.impI (w.primary_after_horizon S t D J ok.wk hp.wk .hyp0))
  unfold inverse
  rw [show scalarAt w.profile.support (var 1 : PTm 2) = Syn.shift w.profile.support from
    TerminalWeightedWitness.read _]
  exact inverse_le hp ht target inv

#print axioms uniform_readings

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex.OrbitWitness
