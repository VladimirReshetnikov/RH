import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.TraceBoxCommonProduct
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumTraceLevel
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumUnitaryCharacter

/-! # A single translation for both ordinary trace columns

Use the integral column of each address with denominator P. A
single set of tests at the prime divisors of 2(CPM)² gives the
local estimates on both columns and the finite character on an
occupied pair. Here C clears the two translations and M is the
norm of the selected level generator. -/

set_option autoImplicit false
set_option maxHeartbeats 2700000
set_option maxRecDepth 40000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumTracePrograms

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan.TraceBox
  (LevelData workingModulus translatedFrame translatedArgs translatedOperator positiveBlocks
    positiveArgs integralA integralB commonInput common_input unitaryFactors)
open LeanProofs.IPRA.QBody (column slotSigns slot_unit_weights)
open PrimeRemainderCofinalPrincipalLevel (cofinalBase windowWidth)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open PrincipalLevelComputedNorm (principalProduct)
open PrincipalLevelModulus (progressionModulus)
open PrincipalLevelOrder (piM)
open SpreadNeighborOrdinaryConductor (conductor)
open TerminalVacuumNegativeNorm (sixth six_times sixth_lt two_dvd_parameter three_dvd_parameter)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def traceColumn := column (ZB.stacked integralA) (ZB.stacked integralB)

def commonResult (f g : PTm 2) (X Y : QBody)
    (U V a b L H M x y B s i t j q p n₀ : PTm n) (π : QT n) :=
  let P := conductor a b
  let k := a+b+num 3
  let T : PTm n := num 2310
  let K := workingModulus P (L*H) one M
  let u := translatedArgs T P U V (sixth a b) K x
  let test := fun r h => commonInput f g X Y traceColumn T P U V (sixth a b) (L*H) one M x zero
    (pairT (phi P) (point (U*V) P y k r h)) q π
  test s i ⋏ test t j ⋏
    (occupied (U*V) P y k s i ⋏ occupied (U*V) P y k t j ⟶
      movedCharacter (translatedOperator f g X Y) positiveBlocks (U*V*phi P) (U*V) P (L*H)
        u (positiveArgs P) y k B s i t j p n₀)

def commonTranslation (f g : PTm 2) (X Y : QBody)
    (U V a b L H M x y B s i t j q p n₀ : PTm n) (π : QT n) :=
  let P := conductor a b
  let T : PTm n := num 2310
  let K := workingModulus P (L*H) one M
  unitaryFactors X Y T P U V (sixth a b) L H K x ⟶
    commonResult f g X Y U V a b L H M x y B s i t j q p n₀ π

theorem common_translation (f g : PTm 2) (X Y : QBody)
    (U V a b L H M x y B s i t j q p n₀ : PTm n) (π : QT n)
    (hl : Γ ⊢[PRAAx] le one L) (hh : Γ ⊢[PRAAx] le one H)
    (data : LevelData Γ (num 2310) (conductor a b) M (a+b+num 3) π) :
    Γ ⊢[PRAAx] commonTranslation f g X Y U V a b L H M x y B s i t j q p n₀ π := by
  let P := conductor a b
  let k := a+b+num 3
  let T : PTm n := num 2310
  let K := workingModulus P (L*H) one M
  let v := translatedFrame T P U V (sixth a b) K x
  unfold commonTranslation
  ipra_enter [hu]
  have input (r h : PTm n) := common_input f g X Y traceColumn T P U V (sixth a b) L H one M k
    x zero (pairT (phi P) (point (U*V) P y k r h)) q π two_dvd_parameter three_dvd_parameter
    (six_times a b) (sixth_lt a b) hl.wk hh.wk (le_refl _) data.wk hu
  have left := input s i
  refine .andI left.andE₁ (.andI (input t j).andE₁ (.impI ?_))
  exact character_of_gram _ _ (slotSigns f g) _ _ P _ _ _ _ y k B s i t j p n₀
    (Common.one_le_mul L H hl.wk2 hh.wk2) data.conductor.wk2 data.annihilator.wk2
    Prf.hyp0 (slot_unit_weights f g U V v) left.andE₂.wk

/-- The ordinary level and its generator are computed from the same input. -/
theorem common_translation_closed (S : Inputs) (w : PTm 1) (f g : PTm 2) (X Y : QBody)
    (U V a b L H x y B s i t j q p n₀ : PTm 1) :
    let o := ordinaryInputs S
    let z := levelThreshold S w
    let Q := progressionModulus o.leftModulus o.twist z
    let m := cofinalBase o z w
    let r := windowWidth o z w
    ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 1
      (commonTranslation f g X Y U V a b (succ L) (succ H) (principalProduct o.twist Q m r)
        x y B s i t j q p n₀ (piM o.twist Q m r)) :=
  closeUniv 1 (common_translation f g X Y U V a b _ _ _ x y B s i t j q p n₀ _
    (Common.one_le_succ L) (Common.one_le_succ H)
    (SpreadRamifiedIndex.level_data (ordinaryInputs S) (levelThreshold S w) w (num 2310) a b
      rfl ordinary_sources (le_refl _) ordinary_progression ordinary_constant))

#print axioms common_translation
#print axioms common_translation_closed

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumTracePrograms
