import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexBasisChoice
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexOrbitBasis

/-! # Local basis prices for the selected orbit

Append the two normalized quotients before the selected basis.
At each exceptional prime the integer generator supplies the local
modulus, and the same quotient domain applies to both denominators. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex.OrbitWitness

open_ipra
open NearRowsCofinal (cutoffCoordinate)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open SignedGammaWindowSelection.Grid (scalarAt)
open TerminalCrossScalar (rows subst_rows)
open TerminalGainArchCofinal (level)
open TerminalGainCofinalSource (data)
open TerminalIndexStack (BasisExponents ThetaCosts)
open TerminalIndexStack.ThetaCosts (atExceptions)
open TerminalLatticeCyclic (normalized subst_normalized)
open TerminalLatticeSample (ratioList ratioData fieldInput)
open TerminalQuotientDomain (domain subst_domain)

variable {Γ : List (Fm PTm 1)} (w : OrbitWitness) (S : Inputs) (t D A B X Y : PTm 1)
variable (u : BasisExponents 2)

def withRatios : OrbitWitness :=
  { w with frame := { w.frame with
    trace := ratioData w.profile w.frame.cut
    cut := ratioList w.profile w.frame.cut A B X Y } }

def basisAllowance : ZT 2 :=
  let s := data S cutoffCoordinate t w.M (level S cutoffCoordinate t D)
  (-(s.rounded.val (var 0) (var 1)))

def basisCosts : ThetaCosts 2 :=
  u.costs w.profile (var 0) (var 1) (scalarAt (w.selectedBasis S t D) (var 1))
    (w.basisAllowance S t D)

def basisInverse := BasisExponents.inverse w.profile w.src.tests.target (var 0) (var 1)

def atRatios (test : Fm PTm 2) :=
  let e := ((w.withRatios A B X Y).withBasis S t D).frame
  let r := w.selectedRank S t D
  let s := data S cutoffCoordinate t w.M (level S cutoffCoordinate t D)
  atExceptions e.trace e.cut r s e.power (w.scheduledSteps S t D) w.maps.width w.maps.width
    e.gamma e.volume test

def ratioTests :=
  w.atRatios S t D A B X Y (u.tests w.profile w.frame.cut A B X Y
    (w.selectedRank S t D) (w.selectedBasis S t D) w.src.tests.target (var 0) (var 1)
    (w.basisAllowance S t D))

private theorem shifted (F : PTm 1) : scalarAt F (var 1 : PTm 2) = Syn.shift F :=
  TerminalWeightedWitness.read F

private theorem degree_at {Δ : List (Fm PTm 2)} {m : PTm 1}
    (h : Δ ⊢[PRAAx] le one (Syn.shift m)) :
    Δ ⊢[PRAAx] le one (scalarAt m (var 1)) := by
  rw [shifted]
  exact h

private theorem domain_at {Δ : List (Fm PTm 2)} {F m : PTm 1}
    (h : Δ ⊢[PRAAx] domain (rows (normalized (Syn.shift F) (Syn.shift m)) (Syn.shift m)) (Syn.shift m)) :
    Δ ⊢[PRAAx] domain (rows (scalarAt (normalized F m) (var 1)) (scalarAt m (var 1))) (scalarAt m (var 1)) := by
  rw [shifted,shifted]
  simp only [Syn.shift,subst_normalized]
  exact h

theorem localBasis_of_ratios
    (field : Γ ⊢[PRAAx] fieldInput w.profile w.frame.cut (w.selectedRank S t D))
    (src : Γ ⊢[PRAAx] w.ratioTests S t D A B X Y u) :
    Γ ⊢[PRAAx] (w.withRatios A B X Y).localBasis S t D (w.basisCosts S t D u) w.basisInverse := by
  have hm := field.andE₁
  have dom : Γ ⊢[PRAAx] domain (rows (normalized w.profile.generator w.profile.degree)
      w.profile.degree) w.profile.degree := field.andE₂.andE₂.andE₁
  have modp := fixed_modulus w.profile w.frame.cut (w.selectedRank S t D) field
  unfold localBasis atExceptions
  ipra_enter [hi,hp,bad] with [hm,dom] using [subst_domain,subst_rows]
  have tests := ((src.allOpen.wk.wk.wk.impE hi).impE hp).impE bad
  refine u.choice w.profile w.frame.cut A B X Y (w.selectedRank S t D) (w.selectedBasis S t D)
    w.src.tests.target (p := var 0) (x := var 1) (z := w.basisAllowance S t D) hp ?_ ?_
    (modp.allOpen.wk.wk.wk.impE hp) tests
  · exact degree_at hm
  · exact domain_at dom

#print axioms localBasis_of_ratios

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex.OrbitWitness
