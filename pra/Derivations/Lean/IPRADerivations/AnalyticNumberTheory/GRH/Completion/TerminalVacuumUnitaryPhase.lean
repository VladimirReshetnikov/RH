import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.TraceBoxSignedAdjoint
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumTranslatedPhase

/-! # Reading the ordinary table bit from two unitary translations

Use the positive trace form after the translations. The two
signature masks determine the original weights and their parity.
The only matrix hypotheses are the unitary tests on X and Y. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 34000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumTracePrograms

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan.TraceBox
  (integralA integralB digitModulus translatedOperator translatedArgs translatedUnitary
    translatedFrame movedTraceDigit positiveBlocks positiveArgs translated_adjoints)
open LeanProofs.IPRA.QBody (slotSigns slot_unit_weights)
open SpreadNeighborOrdinaryConductor (conductor)
open TerminalVacuumOrdinary (conductor_positive)
open TerminalVacuumNegativeNorm (sixth)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def unitaryTableLaw (f g : PTm 2) (X Y : QBody) (U V a b y B s i t j L H x : PTm n) :=
  let P := conductor a b
  let k := a+b+num 3
  let T : PTm n := num 2310
  let K := digitModulus P (L*H) two
  let u := translatedArgs T P U V (sixth a b) K x
  let A := point (U*V) P y k s i
  let D := point (U*V) P y k t j
  occupied (U*V) P y k s i ⋏ occupied (U*V) P y k t j ⟶
    translatedUnitary X Y T P U V (sixth a b) L H K x ⟶
    tableBit (U*V) P y k B s i t j ≐ movedTraceDigit (translatedOperator f g X Y) positiveBlocks
      integralA integralB (U*V*phi P) (U*V) (phi P) P T (num 9239) (L*H) u (positiveArgs P) A D two

theorem unitary_table (f g : PTm 2) (X Y : QBody) (U V a b y B s i t j L H x : PTm n)
    (hl : Γ ⊢[PRAAx] le one L) (hh : Γ ⊢[PRAAx] le one H) :
    Γ ⊢[PRAAx] unitaryTableLaw f g X Y U V a b y B s i t j L H x := by
  let P := conductor a b
  let T : PTm n := num 2310
  let K := digitModulus P (L*H) two
  let v := translatedFrame T P U V (sixth a b) K x
  have h := translated_table f g X Y positiveBlocks (slotSigns f g)
    U V a b y B s i t j (pairT V v) L H x (positiveArgs P) hl hh
  have adj := translated_adjoints f g X Y T P U V (sixth a b) K x (conductor_positive a b) (Γ := Γ)
  unfold unitaryTableLaw
  ipra_enter [occupiedPair,unitary]
  have d := Prf.impE (Prf.impE h.wk2 occupiedPair) (slot_unit_weights f g U V v)
  exact .impE (.impE d unitary) adj.wk2

theorem unitary_table_closed (f g : PTm 2) (X Y : QBody) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 13
      (unitaryTableLaw f g X Y (var 0) (var 1) (var 2) (var 3) (var 4) (var 5)
        (var 6) (var 7) (var 8) (var 9) (succ (var 10)) (succ (var 11)) (var 12)) :=
  closeUniv 13 (unitary_table f g X Y _ _ _ _ _ _ _ _ _ _ _ _ _
    (Common.one_le_succ _) (Common.one_le_succ _))

#print axioms unitary_table
#print axioms unitary_table_closed

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumTracePrograms
