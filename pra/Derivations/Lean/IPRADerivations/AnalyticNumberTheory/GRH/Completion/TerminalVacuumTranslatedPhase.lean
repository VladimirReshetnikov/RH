import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.TraceBoxTranslatedDigit
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumMovedPhase
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumSixthNorm

/-! # The ordinary table bit for translated frames

For an ordinary conductor the diagonal factors already have the
required local norms. Reduce the common change of frame on occupied
addresses to the local unitary and adjoint tests at bit precision. -/

set_option autoImplicit false
set_option maxHeartbeats 2700000
set_option maxRecDepth 34000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumTracePrograms

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan.TraceBox
  (integralA integralB digitModulus translatedOperator translatedArgs translatedUnitary
    translatedAdjoints movedTraceDigit translated_gram)
open SpreadNeighborOrdinaryConductor (conductor)
open TerminalVacuumOrdinary (conductor_positive conductor_dvd)
open TerminalVacuumNegativeNorm (sixth six_times sixth_lt two_dvd_parameter three_dvd_parameter)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def translatedTableLaw (f g : PTm 2) (X Y G : QBody) (w : ZB)
    (U V a b y B s i t j z L H x r : PTm n) :=
  let P := conductor a b
  let k := a+b+num 3
  let T : PTm n := num 2310
  let K := digitModulus P (L*H) two
  let u := translatedArgs T P U V (sixth a b) K x
  let A := point (U*V) P y k s i
  let D := point (U*V) P y k t j
  occupied (U*V) P y k s i ⋏ occupied (U*V) P y k t j ⟶
    ZB.unitWeights w (U*V) z two ⟶
    translatedUnitary X Y T P U V (sixth a b) L H K x ⟶
    translatedAdjoints f g X Y G w T P U V (sixth a b) K x r z ⟶
    tableBit (U*V) P y k B s i t j ≐ movedTraceDigit (translatedOperator f g X Y) G
      integralA integralB (U*V*phi P) (U*V) (phi P) P T (num 9239) (L*H) u r A D two

theorem translated_table (f g : PTm 2) (X Y G : QBody) (w : ZB)
    (U V a b y B s i t j z L H x r : PTm n) (hl : Γ ⊢[PRAAx] le one L)
    (hh : Γ ⊢[PRAAx] le one H) :
    Γ ⊢[PRAAx] translatedTableLaw f g X Y G w U V a b y B s i t j z L H x r := by
  let P := conductor a b
  let K := digitModulus P (L*H) two
  let u := translatedArgs (num 2310) P U V (sixth a b) K x
  have m := moved_table (translatedOperator f g X Y) G w (U*V*phi P) (L*H) u r
    (U*V) P y (a+b+num 3) B s i t j z (Common.one_le_mul L H hl hh)
    (conductor_positive a b) (conductor_dvd a b)
  unfold translatedTableLaw
  ipra_enter [h,hw,hu,hadj]
  refine .impE (.impE (.impE m.wk2.wk2 h) hw) ?_
  exact translated_gram f g X Y G w (num 2310) P U V (sixth a b) L H x r z two
    two_dvd_parameter three_dvd_parameter (conductor_positive a b) (six_times a b)
    (sixth_lt a b) hl.wk2.wk2 hh.wk2.wk2 Common.one_le_two hu hadj

theorem translated_table_closed (f g : PTm 2) (X Y G : QBody) (w : ZB) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 15
      (translatedTableLaw f g X Y G w (var 0) (var 1) (var 2) (var 3) (var 4) (var 5)
        (var 6) (var 7) (var 8) (var 9) (var 10) (succ (var 11)) (succ (var 12))
        (var 13) (var 14)) :=
  closeUniv 15 (translated_table f g X Y G w _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (Common.one_le_succ _) (Common.one_le_succ _))

#print axioms translated_table
#print axioms translated_table_closed

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumTracePrograms
