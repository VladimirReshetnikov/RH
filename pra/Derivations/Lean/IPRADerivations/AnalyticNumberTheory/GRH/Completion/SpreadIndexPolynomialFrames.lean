import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.TraceBoxPolynomialFrames
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumTraceLevel

/-! # The ordinary trace filter with two polynomial inverse tests

The two identities at the tested prime powers give a single
denominator bound for all input coordinates. The trace estimate
itself only uses the forward pair of polynomial frames. -/

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 29000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan.TraceBox
  (polynomialLaw polynomial_law)
open PrimeRemainderCofinalPrincipalLevel (cofinalBase windowWidth)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open PrincipalLevelComputedNorm (principalProduct)
open PrincipalLevelModulus (progressionModulus)
open PrincipalLevelOrder (piM)
open SpreadNeighborOrdinaryConductor (conductor)
open TerminalVacuumTracePrograms
  (ordinaryInputs ordinary_sources ordinary_constant ordinary_progression levelThreshold)

variable {Γ : List (Fm PTm 1)} (s : Inputs) (x t : PTm 1)

def polynomialTrace (R A B D W : QBody) (e f : ZT 1) (U V C d E a b u r y q : PTm 1) :=
  let o := ordinaryInputs s
  let Q := progressionModulus o.leftModulus o.twist x
  let m := cofinalBase o x t
  let w := windowWidth o x t
  polynomialLaw R A B D W e f (num 2310) (conductor a b) U V C d E
    (principalProduct o.twist Q m w) u r y q (piM o.twist Q m w)

theorem polynomial_frames (R A B D W : QBody) (e f : ZT 1) (U V C d E a b u r y q : PTm 1)
    (hx : Γ ⊢[PRAAx] le (levelThreshold s t) x) (hc : Γ ⊢[PRAAx] le one C)
    (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] polynomialTrace s x t R A B D W e f U V C d E a b u r y q :=
  polynomial_law R A B D W e f (num 2310) _ U V C d E _ _ u r y q _ hc hd
    (level_data (ordinaryInputs s) x t (num 2310) a b rfl ordinary_sources hx
      ordinary_progression ordinary_constant)

theorem polynomial_frames_closed (R A B D W : QBody) (e f : ZT 1) (U V C d E a b u r y q : PTm 1) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 1
      (polynomialTrace s (levelThreshold s t) t R A B D W e f U V (succ C) (succ d) (succ E) a b u r y q) :=
  closeUniv 1 (polynomial_frames s _ t R A B D W e f U V _ _ (succ E) a b u r y q
    (le_refl _) (Common.one_le_succ C) (Common.one_le_succ d))

#print axioms polynomial_frames
#print axioms polynomial_frames_closed

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex
