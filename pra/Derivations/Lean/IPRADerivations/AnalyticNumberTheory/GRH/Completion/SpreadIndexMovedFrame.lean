import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.TraceBoxMovedQuotient
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumTraceLevel

/-! # The two-sided trace filter at the ordinary primes

At the selected level the product and its local support depend on
the three supplied matrices. A scaled inverse row, when verified
at the finite precision in the test, gives a bound on the input
denominator. This is the arithmetic assertion for a given frame. -/

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 29000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan.TraceBox (movedLaw moved_law)
open PrimeRemainderCofinalPrincipalLevel (cofinalBase windowWidth)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open PrincipalLevelComputedNorm (principalProduct)
open PrincipalLevelModulus (progressionModulus)
open PrincipalLevelOrder (piM)
open SpreadNeighborOrdinaryConductor (conductor)
open TerminalVacuumTracePrograms
  (ordinaryInputs ordinary_sources ordinary_constant ordinary_progression levelThreshold)

variable {Γ : List (Fm PTm 1)} (s : Inputs) (x t : PTm 1)

def movedTrace (A X B : QBody) (r s' : ZB) (U V C d E a b y z j i h k p : PTm 1) (v : QT 1) :=
  let u := ordinaryInputs s
  let Q := progressionModulus u.leftModulus u.twist x
  let m := cofinalBase u x t
  let w := windowWidth u x t
  movedLaw A X B r s' U V (num 2310) (conductor a b) C d E (principalProduct u.twist Q m w)
    y z j i h k p (piM u.twist Q m w) v

theorem moved_frame (A X B : QBody) (r s' : ZB) (U V C d E a b y z j i h k p : PTm 1) (v : QT 1)
    (hx : Γ ⊢[PRAAx] le (levelThreshold s t) x) (hc : Γ ⊢[PRAAx] le one C)
    (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] movedTrace s x t A X B r s' U V C d E a b y z j i h k p v :=
  moved_law A X B r s' U V (num 2310) _ C d E _ _ y z j i h k p _ v hc hd
    (level_data (ordinaryInputs s) x t (num 2310) a b rfl ordinary_sources hx
      ordinary_progression ordinary_constant)

theorem moved_frame_closed (A X B : QBody) (r s' : ZB)
    (U V C d E a b y z j i h k p : PTm 1) (v : QT 1) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 1
      (movedTrace s (levelThreshold s t) t A X B r s' U V (succ C) (succ d) E a b y z j i h k p v) :=
  closeUniv 1 (moved_frame s _ t A X B r s' U V _ _ E a b y z j i h k p v
    (le_refl _) (Common.one_le_succ C) (Common.one_le_succ d))

#print axioms moved_frame
#print axioms moved_frame_closed

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex
