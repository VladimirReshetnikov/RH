import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.TraceBoxCyclotomicFrame
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumTraceLevel

/-! # The ordinary trace mean on cyclotomic matrices

The input basis and both regular actions are computed from the
ordinary conductor and the supplied polynomial coefficients.
The output quotient is common to the tested primes. The input
bound still requires the inverse tests on the computed columns. -/

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 29000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan.TraceBox
  (cyclotomicLaw cyclotomic_law)
open PrimeRemainderCofinalPrincipalLevel (cofinalBase windowWidth)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open PrincipalLevelComputedNorm (principalProduct)
open PrincipalLevelModulus (progressionModulus)
open PrincipalLevelOrder (piM)
open SpreadNeighborOrdinaryConductor (conductor)
open TerminalVacuumTracePrograms
  (ordinaryInputs ordinary_sources ordinary_constant ordinary_progression levelThreshold)

variable {Γ : List (Fm PTm 1)} (s : Inputs) (x t : PTm 1)

def cyclotomicTrace (R A B W : QBody) (U V C d E a b u r y h z q p i j k : PTm 1) :=
  let o := ordinaryInputs s
  let Q := progressionModulus o.leftModulus o.twist x
  let m := cofinalBase o x t
  let w := windowWidth o x t
  cyclotomicLaw R A B W (num 2310) (conductor a b) U V C d E
    (principalProduct o.twist Q m w) u r y h z q p i j k (piM o.twist Q m w)

theorem cyclotomic_frame (R A B W : QBody) (U V C d E a b u r y h z q p i j k : PTm 1)
    (hx : Γ ⊢[PRAAx] le (levelThreshold s t) x) (hc : Γ ⊢[PRAAx] le one C)
    (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] cyclotomicTrace s x t R A B W U V C d E a b u r y h z q p i j k :=
  cyclotomic_law R A B W (num 2310) _ U V C d E _ _ u r y h z q p i j k _ hc hd
    (level_data (ordinaryInputs s) x t (num 2310) a b rfl ordinary_sources hx
      ordinary_progression ordinary_constant)

theorem cyclotomic_frame_closed (R A B W : QBody) (U V C d E a b u r y h z q p i j k : PTm 1) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 1
      (cyclotomicTrace s (levelThreshold s t) t R A B W U V (succ C) (succ d) (succ E)
        a b u r y h z q p i j k) :=
  closeUniv 1 (cyclotomic_frame s _ t R A B W U V _ _ (succ E) a b u r y h z q p i j k
    (le_refl _) (Common.one_le_succ C) (Common.one_le_succ d))

#print axioms cyclotomic_frame
#print axioms cyclotomic_frame_closed

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex
