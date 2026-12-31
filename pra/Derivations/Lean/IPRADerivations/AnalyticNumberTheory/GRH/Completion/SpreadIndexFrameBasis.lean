import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.TraceBoxBasisEstimate
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumTraceLevel

/-! # Testing the ordinary change of frame on input basis vectors

The first estimate computes the mean from the two-sided images
of the basis matrices. The second specializes to a scalar forward
matrix with its inverse test already proved. Both allow an
arbitrary input column at the chosen ordinary level. -/

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 29000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan.TraceBox
  (basisLaw basis_law diagonalLaw diagonal_law)
open PrimeRemainderCofinalPrincipalLevel (cofinalBase windowWidth)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open PrincipalLevelComputedNorm (principalProduct)
open PrincipalLevelModulus (progressionModulus)
open PrincipalLevelOrder (piM)
open SpreadNeighborOrdinaryConductor (conductor)
open TerminalVacuumTracePrograms
  (ordinaryInputs ordinary_sources ordinary_constant ordinary_progression levelThreshold)

variable {Γ : List (Fm PTm 1)} (s : Inputs) (x t : PTm 1)

def basisTrace (R A X B W : QBody) (U V N C d E a b j k u y v r : PTm 1) :=
  let o := ordinaryInputs s
  let Q := progressionModulus o.leftModulus o.twist x
  let m := cofinalBase o x t
  let w := windowWidth o x t
  let M := principalProduct o.twist Q m w
  let π := piM o.twist Q m w
  let P := conductor a b
  basisLaw R A X B W U V N (num 2310) P C d E M j k u y v r π ⋏
    diagonalLaw W (U*V) (num 2310) P C d M j k v r π

theorem basis_frame (R A X B W : QBody) (U V N C d E a b j k u y v r : PTm 1)
    (hx : Γ ⊢[PRAAx] le (levelThreshold s t) x) (hc : Γ ⊢[PRAAx] le one C)
    (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] basisTrace s x t R A X B W U V N C d E a b j k u y v r := by
  have data := level_data (ordinaryInputs s) x t (num 2310) a b rfl ordinary_sources hx
    ordinary_progression ordinary_constant
  exact .andI (basis_law R A X B W U V N _ _ C d E _ _ j k u y v r _ hc hd data)
    (diagonal_law W (U*V) _ _ C d _ _ j k v r _ hc hd data)

theorem basis_frame_closed (R A X B W : QBody) (U V N C d E a b j k u y v r : PTm 1) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 1
      (basisTrace s (levelThreshold s t) t R A X B W U V N (succ C) (succ d) (succ E) a b j k u y v r) :=
  closeUniv 1 (basis_frame s _ t R A X B W U V N _ _ (succ E) a b j k u y v r
    (le_refl _) (Common.one_le_succ C) (Common.one_le_succ d))

#print axioms basis_frame
#print axioms basis_frame_closed

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex
