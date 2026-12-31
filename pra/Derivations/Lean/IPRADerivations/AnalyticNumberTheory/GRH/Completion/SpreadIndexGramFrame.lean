import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.TraceBoxGramFrame
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumTraceLevel

/-! # Ordinary trace estimate with two signed Hermitian frames

Read the signature from a mask for each space. Only the two
point matrices and their clearing factors enter the formula.
Their local Gram identities imply a common denominator bound
for the whole input. -/

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 29000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex

open_ipra
open LeanProofs.IPRA.QBody (signature signature_signs)
open LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan.TraceBox
  (gramLaw gram_law)
open PrimeRemainderCofinalPrincipalLevel (cofinalBase windowWidth)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open PrincipalLevelComputedNorm (principalProduct)
open PrincipalLevelModulus (progressionModulus)
open PrincipalLevelOrder (piM)
open SpreadNeighborOrdinaryConductor (conductor)
open TerminalVacuumTracePrograms
  (ordinaryInputs ordinary_sources ordinary_constant ordinary_progression levelThreshold)

variable {Γ : List (Fm PTm 1)} (s : Inputs) (x t : PTm 1)

def gramTrace (f g : PTm 2) (X Y W : QBody) (U V L H d a b u r y q : PTm 1) :=
  let o := ordinaryInputs s
  let Q := progressionModulus o.leftModulus o.twist x
  let m := cofinalBase o x t
  let w := windowWidth o x t
  gramLaw (signature f) (signature g) X Y W (num 2310) (conductor a b) U V L H d
    (principalProduct o.twist Q m w) u r y q (piM o.twist Q m w)

theorem gram_frame (f g : PTm 2) (X Y W : QBody) (U V L H d a b u r y q : PTm 1)
    (hx : Γ ⊢[PRAAx] le (levelThreshold s t) x) (hl : Γ ⊢[PRAAx] le one L)
    (hh : Γ ⊢[PRAAx] le one H) (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] gramTrace s x t f g X Y W U V L H d a b u r y q :=
  gram_law _ _ X Y W (num 2310) _ U V L H d _ _ u r y q _ hl hh hd
    (signature_signs f _ _) (signature_signs g _ _)
    (level_data (ordinaryInputs s) x t (num 2310) a b rfl ordinary_sources hx
      ordinary_progression ordinary_constant)

theorem gram_frame_closed (f g : PTm 2) (X Y W : QBody) (U V L H d a b u r y q : PTm 1) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 1
      (gramTrace s (levelThreshold s t) t f g X Y W U V (succ L) (succ H) (succ d) a b u r y q) :=
  closeUniv 1 (gram_frame s _ t f g X Y W U V _ _ _ a b u r y q
    (le_refl _) (Common.one_le_succ L) (Common.one_le_succ H) (Common.one_le_succ d))

#print axioms gram_frame
#print axioms gram_frame_closed

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex
