import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.TraceBoxTranslatedPoints
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumSixthNorm
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumTraceLevel

/-! # Trace and denominator bounds for two translated points

The ordinary parameters specify the base points. Only the two
cleared translations are supplied separately, and their local
unitary identities suffice for the denominator bound on support. -/

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 29000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex

open_ipra
open TerminalVacuumNegativeNorm (sixth six_times sixth_lt two_dvd_parameter three_dvd_parameter)
open LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan.TraceBox
  (translatedLaw translated_law localTranslatedLaw local_translated_law)
open PrimeRemainderCofinalPrincipalLevel (cofinalBase windowWidth)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open PrincipalLevelComputedNorm (principalProduct)
open PrincipalLevelModulus (progressionModulus)
open PrincipalLevelOrder (piM)
open SpreadNeighborOrdinaryConductor (conductor)
open TerminalVacuumTracePrograms
  (ordinaryInputs ordinary_sources ordinary_constant ordinary_progression levelThreshold)

variable {Γ : List (Fm PTm 1)} (s : Inputs) (x t : PTm 1)

def translatedTrace (f g : PTm 2) (X Y W : QBody) (U V L H d a b u r y q : PTm 1) :=
  let o := ordinaryInputs s
  let Q := progressionModulus o.leftModulus o.twist x
  let m := cofinalBase o x t
  let w := windowWidth o x t
  translatedLaw f g X Y W (num 2310) (conductor a b) U V (sixth a b) L H d
    (principalProduct o.twist Q m w) u r y q (piM o.twist Q m w)

theorem translated_points (f g : PTm 2) (X Y W : QBody) (U V L H d a b u r y q : PTm 1)
    (hx : Γ ⊢[PRAAx] le (levelThreshold s t) x)
    (hl : Γ ⊢[PRAAx] le one L) (hh : Γ ⊢[PRAAx] le one H) (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] translatedTrace s x t f g X Y W U V L H d a b u r y q :=
  translated_law f g X Y W (num 2310) _ U V _ L H d _ _ u r y q _ two_dvd_parameter
    three_dvd_parameter (six_times a b) (sixth_lt a b) hl hh hd
    (level_data (ordinaryInputs s) x t (num 2310) a b rfl ordinary_sources hx
      ordinary_progression ordinary_constant)

theorem translated_points_closed (f g : PTm 2) (X Y W : QBody) (U V L H d a b u r y q : PTm 1) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 1
      (translatedTrace s (levelThreshold s t) t f g X Y W U V (succ L) (succ H) (succ d) a b u r y q) :=
  closeUniv 1 (translated_points s _ t f g X Y W U V _ _ _ a b u r y q
    (le_refl _) (Common.one_le_succ L) (Common.one_le_succ H) (Common.one_le_succ d))

def localTranslatedTrace (f g : PTm 2) (X Y W : QBody) (U V L H d a b u r y q : PTm 1) :=
  let o := ordinaryInputs s
  let Q := progressionModulus o.leftModulus o.twist x
  let m := cofinalBase o x t
  let w := windowWidth o x t
  localTranslatedLaw f g X Y W (num 2310) (conductor a b) U V (sixth a b) L H d
    (principalProduct o.twist Q m w) u r y q (piM o.twist Q m w)

theorem local_translated_closed (f g : PTm 2) (X Y W : QBody) (U V L H d a b u r y q : PTm 1) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 1
      (localTranslatedTrace s (levelThreshold s t) t f g X Y W U V (succ L) (succ H) (succ d) a b u r y q) :=
  closeUniv 1 (local_translated_law f g X Y W (num 2310) _ U V _ _ _ _ _ _ u r y q _
    two_dvd_parameter three_dvd_parameter (six_times a b) (sixth_lt a b)
    (Common.one_le_succ L) (Common.one_le_succ H) (Common.one_le_succ d)
    (level_data (ordinaryInputs s) (levelThreshold s t) t (num 2310) a b rfl ordinary_sources
      (le_refl _) ordinary_progression ordinary_constant))

#print axioms local_translated_closed
#print axioms translated_points
#print axioms translated_points_closed

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex
