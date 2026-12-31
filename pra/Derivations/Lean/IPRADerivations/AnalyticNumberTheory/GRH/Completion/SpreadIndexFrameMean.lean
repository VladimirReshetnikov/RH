import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.TraceBoxPrimeMean
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumTraceLevel

/-! # The finite frame estimate at the selected ordinary primes

The two signed matrices supply the numerator of the frame in the
power basis, with denominator P H. No relation between H and the
selected primes is required. The construction of matrices for the
adelic action remains separate. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 29000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan.TraceBox
  (digitLaw digit_mean assembledLaw assembled_mean primeEstimate prime_estimate)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPrincipalLevel (cofinalBase windowWidth)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open PrimeWindowSupplyCofinal (cutoffWithSupply)
open PrimeWindowTowerFinalSubstitution (supplyThreshold)
open PrincipalLevelComputedNorm (principalProduct)
open PrincipalLevelModulus (progressionModulus)
open PrincipalLevelOrder (piM)
open PrincipalLevelSplitRoot (formConstant)
open SpreadNeighborOrdinaryConductor (conductor)
open TerminalVacuumTracePrograms
  (ordinaryInputs ordinary_sources ordinary_constant ordinary_progression levelThreshold)

variable {Γ : List (Fm PTm 1)} (s : Inputs) (x t : PTm 1)

def frameTrace (R S f : ZB) (L W T H r v p y j : PTm 1) :=
  let d := s.twist
  let Q := progressionModulus s.leftModulus d x
  let b := cofinalBase s x t
  let w := windowWidth s x t
  digitLaw R S f L W T (conductor r v) H (principalProduct d Q b w)
    (r+v+num 3) p y j (piM d Q b w)

theorem frame_trace (R S f : ZB) (L W T H r v p y j : PTm 1)
    (left : s.leftModulus = num 18480)
    (src : Γ ⊢[PRAAx] source s.leftModulus s.twist ⋏ source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithSupply supplyThreshold s t) x)
    (div : Γ ⊢[PRAAx] dvd s.leftModulus (two*(s.twist+one)))
    (eq : Γ ⊢[PRAAx] formConstant s.twist ≐ T) (hh : Γ ⊢[PRAAx] le one H) :
    Γ ⊢[PRAAx] frameTrace s x t R S f L W T H r v p y j :=
  digit_mean R S f L W T _ H _ _ p y j _ hh (level_data s x t T r v left src large div eq)

theorem ordinary_frame (R S f : ZB) (L W H r v p y j : PTm 1)
    (hx : Γ ⊢[PRAAx] le (levelThreshold s t) x) (hh : Γ ⊢[PRAAx] le one H) :
    Γ ⊢[PRAAx] frameTrace (ordinaryInputs s) x t R S f L W (num 2310) H r v p y j :=
  frame_trace (ordinaryInputs s) x t R S f L W _ H r v p y j rfl
    ordinary_sources hx ordinary_progression ordinary_constant hh

/-- The selected level and the denominator require no hypotheses in the closed instance. -/
theorem ordinary_frame_closed (R S f : ZB) (L W H r v p y j : PTm 1) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 1
      (frameTrace (ordinaryInputs s) (levelThreshold s t) t
        R S f L W (num 2310) (succ H) r v p y j) :=
  closeUniv 1 (ordinary_frame s _ t R S f L W (succ H) r v p y j (le_refl _) (Common.one_le_succ H))

/-- Each rational prime supplies the two matrices and the input vector
in the power basis. No simultaneous representatives are assumed. -/
def localTrace (R S f : ZB) (L W H r v p y j : PTm 1) :=
  let u := ordinaryInputs s
  let Q := progressionModulus u.leftModulus u.twist x
  let b := cofinalBase u x t
  let w := windowWidth u x t
  assembledLaw R S f L W (num 2310) (conductor r v) H (principalProduct u.twist Q b w)
    (r+v+num 3) p y j (piM u.twist Q b w)

theorem local_frame (R S f : ZB) (L W H r v p y j : PTm 1)
    (hx : Γ ⊢[PRAAx] le (levelThreshold s t) x) (hh : Γ ⊢[PRAAx] le one H) :
    Γ ⊢[PRAAx] localTrace s x t R S f L W H r v p y j :=
  assembled_mean R S f L W (num 2310) _ H _ _ p y j _ hh
    (level_data (ordinaryInputs s) x t (num 2310) r v rfl ordinary_sources hx
      ordinary_progression ordinary_constant)

theorem local_frame_closed (R S f : ZB) (L W H r v p y j : PTm 1) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 1
      (localTrace s (levelThreshold s t) t R S f L W (succ H) r v p y j) :=
  closeUniv 1 (local_frame s _ t R S f L W (succ H) r v p y j (le_refl _) (Common.one_le_succ H))

/-- On the chosen ordinary level, support is tested at the two roots
over the conductor and by principal divisibility everywhere else. -/
theorem prime_frame_closed (R S f : ZB) (L W H r v p y j : PTm 1) :
    let u := ordinaryInputs s
    let z := levelThreshold s t
    let Q := progressionModulus u.leftModulus u.twist z
    let b := cofinalBase u z t
    let w := windowWidth u z t
    ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 1
      (primeEstimate R S f L W (num 2310) (conductor r v) (succ H)
        (principalProduct u.twist Q b w) p y j (piM u.twist Q b w)) :=
  closeUniv 1 (prime_estimate R S f L W (num 2310) _ _ _ _ p y j _ (Common.one_le_succ H)
    (level_data (ordinaryInputs s) (levelThreshold s t) t (num 2310) r v rfl ordinary_sources
      (le_refl _) ordinary_progression ordinary_constant))

#print axioms prime_frame_closed
#print axioms local_frame
#print axioms local_frame_closed
#print axioms frame_trace
#print axioms ordinary_frame
#print axioms ordinary_frame_closed

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex
