import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.TraceBoxDiagonalFrame
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumSixthNorm
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumTraceLevel

/-! # Ordinary trace bounds for the integral signed base points

The two masks determine the polynomial matrices at each prime.
Neither a local Gram certificate nor an inverse matrix is an
input to the closed theorem. -/

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 29000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex

open_ipra
open TerminalVacuumNegativeNorm (sixth six_times sixth_lt two_dvd_parameter three_dvd_parameter)
open LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan.TraceBox
  (diagonalFrameLaw diagonal_frame_law)
open PrimeRemainderCofinalPrincipalLevel (cofinalBase windowWidth)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open PrincipalLevelComputedNorm (principalProduct)
open PrincipalLevelModulus (progressionModulus)
open PrincipalLevelOrder (piM)
open SpreadNeighborOrdinaryConductor (conductor)
open TerminalVacuumTracePrograms
  (ordinaryInputs ordinary_sources ordinary_constant ordinary_progression levelThreshold)

variable {Γ : List (Fm PTm 1)} (s : Inputs) (x t : PTm 1)

def diagonalFrameTrace (f g : PTm 2) (W : QBody) (U V d a b u r y q : PTm 1) :=
  let o := ordinaryInputs s
  let Q := progressionModulus o.leftModulus o.twist x
  let m := cofinalBase o x t
  let w := windowWidth o x t
  diagonalFrameLaw f g W (num 2310) (conductor a b) U V (sixth a b) d
    (principalProduct o.twist Q m w) u r y q (piM o.twist Q m w)

theorem diagonal_frame (f g : PTm 2) (W : QBody) (U V d a b u r y q : PTm 1)
    (hx : Γ ⊢[PRAAx] le (levelThreshold s t) x) (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] diagonalFrameTrace s x t f g W U V d a b u r y q :=
  diagonal_frame_law f g W (num 2310) _ U V _ d _ _ u r y q _ two_dvd_parameter
    three_dvd_parameter (six_times a b) (sixth_lt a b) hd
    (level_data (ordinaryInputs s) x t (num 2310) a b rfl ordinary_sources hx
      ordinary_progression ordinary_constant)

theorem diagonal_frame_closed (f g : PTm 2) (W : QBody) (U V d a b u r y q : PTm 1) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 1
      (diagonalFrameTrace s (levelThreshold s t) t f g W U V (succ d) a b u r y q) :=
  closeUniv 1 (diagonal_frame s _ t f g W U V _ a b u r y q
    (le_refl _) (Common.one_le_succ d))

#print axioms diagonal_frame
#print axioms diagonal_frame_closed

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex
