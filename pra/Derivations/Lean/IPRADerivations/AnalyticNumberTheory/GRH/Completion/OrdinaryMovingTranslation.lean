import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.TraceBoxTranslationIdentity
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryMovingTracePoints
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumCommonTranslation

/-! # Simultaneous support and character for the moving ordinary twist

Use the selected discriminant throughout the two shell addresses, the
translated frame, the level data and the binary character. The same
translation works at every pair of addresses. -/

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 44000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryMovingTrace

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan.TraceBox
  (LevelData workingModulus translatedFrame translatedArgs translatedOperator positiveBlocks
    positiveArgs integralA integralB commonInput common_input unitaryFactors
    binaryCharacter binary_character_of_gram working_base_positive digit_modulus_positive
    residueLeft residueRight translationCount translationIdentity translation_identity
    translationRep translation_at)
open LeanProofs.IPRA.QBody (slotSigns slot_unit_weights)
open OrdinaryTwistParameter (coefficient coefficient_spec)
open SpreadNeighborOrdinaryConductor (conductor)
open TerminalVacuumNegativeNorm (sixth six_times sixth_lt two_dvd_parameter three_dvd_parameter)
open TerminalVacuumTracePrograms (traceColumn)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem parameter_dvd (d : PTm n) : Γ ⊢[PRAAx] dvd (num 2310) (coefficient d) := by
  apply dvd_of_multiple (k := two*quo d (num 18480)+one)
  unfold coefficient
  ipra_ring

def commonResult (f g : PTm 2) (X Y : QBody)
    (U V a b d L H M x y B s i t j q p n₀ : PTm n) (π : QT n) :=
  let P := conductor a b
  let k := a+b+num 3
  let T := coefficient d
  let K := workingModulus P (L*H) one M
  let u := translatedArgs T P U V (sixth a b) K x
  let z := fun r h => point (U*V) P d y k r h
  let test := fun r h => commonInput f g X Y traceColumn T P U V (sixth a b) (L*H) one M x zero
    (pairT (phi P) (z r h)) q π
  test s i ⋏ test t j ⋏
    (occupied (U*V) P d y k s i ⋏ occupied (U*V) P d y k t j ⟶
      binaryCharacter (translatedOperator f g X Y) positiveBlocks integralA integralB
        (U*V*phi P) (U*V) (phi P) P T d (L*H) u (positiveArgs P) (z s i) (z t j)
        (tableBit (U*V) P d y k B s i t j) p n₀)

theorem common_translation (f g : PTm 2) (X Y : QBody)
    (U V a b d L H M x y B s i t j q p n₀ : PTm n) (π : QT n)
    (res : Γ ⊢[PRAAx] rem d (num 18480) ≐ num 9239)
    (hl : Γ ⊢[PRAAx] le one L) (hh : Γ ⊢[PRAAx] le one H)
    (data : LevelData Γ (coefficient d) (conductor a b) M (a+b+num 3) π)
    (hu : Γ ⊢[PRAAx] unitaryFactors X Y (coefficient d) (conductor a b) U V (sixth a b)
      L H (workingModulus (conductor a b) (L*H) one M) x) :
    Γ ⊢[PRAAx] commonResult f g X Y U V a b d L H M x y B s i t j q p n₀ π := by
  let P := conductor a b
  let k := a+b+num 3
  let T := coefficient d
  let K := workingModulus P (L*H) one M
  let v := translatedFrame T P U V (sixth a b) K x
  have even := dvd_trans_all two_dvd_parameter (parameter_dvd (Γ := Γ) d)
  have three := dvd_trans_all three_dvd_parameter (parameter_dvd (Γ := Γ) d)
  have c := coefficient_spec res
  have hd := le_trans c.andE₂.andE₁ c.andE₂.andE₂.andE₁
  have input (r h : PTm n) := common_input f g X Y traceColumn T P U V (sixth a b) L H one M k
    x zero (pairT (phi P) (point (U*V) P d y k r h)) q π even three
    (six_times a b) (sixth_lt a b) hl hh (le_refl _) data hu
  have left := input s i
  refine .andI left.andE₁ (.andI (input t j).andE₁ (.impI ?_))
  ipra_branch pair
  have e := character_on_points (U*V) P d y k B s i t j data.conductor.wk
    data.annihilator.wk even.wk pair.andE₁ pair.andE₂
  exact binary_character_of_gram _ _ integralA integralB (slotSigns f g) _ _ _ P T d _ _ _ _ _ _ _ p n₀
    c.andE₁.eqSymm.wk hd.wk (Common.one_le_mul L H hl.wk hh.wk) data.conductor.wk
    e.andE₁ e.andE₂ (slot_unit_weights f g U V v) left.andE₂.wk

def listedTranslation (f g : PTm 2) (U V a b d L H M r y B s i t j q p n₀ : PTm n) (π : QT n) :=
  let P := conductor a b
  let T := coefficient d
  let K := workingModulus P (L*H) one M
  let N := translationCount T P U V (sixth a b) L H K
  let x := translationRep T P U V (sixth a b) L H K r
  lt (translationIdentity T P U V (sixth a b) L H K) N ⋏
    (lt r N ⟶ commonResult f g residueLeft residueRight U V a b d L H M x y B s i t j q p n₀ π)

theorem listed_translation (f g : PTm 2) (U V a b d L H M r y B s i t j q p n₀ : PTm n)
    (π : QT n) (res : Γ ⊢[PRAAx] rem d (num 18480) ≐ num 9239)
    (hl : Γ ⊢[PRAAx] le one L) (hh : Γ ⊢[PRAAx] le one H)
    (data : LevelData Γ (coefficient d) (conductor a b) M (a+b+num 3) π) :
    Γ ⊢[PRAAx] listedTranslation f g U V a b d L H M r y B s i t j q p n₀ π := by
  let T := coefficient d
  let P := conductor a b
  let K := workingModulus P (L*H) one M
  have hk := digit_modulus_positive _ _ _ data.conductor (Common.one_le_mul L H hl hh)
    (working_base_positive one M (le_refl _) data.positive)
  have h := translation_identity T P U V (sixth a b) L H K data.conductor hk
  refine .andI h.andE₁ (.impI ?_)
  ipra_branch hr
  have u := translation_at T P U V (sixth a b) L H K r data.conductor.wk hk.wk hr
  exact common_translation f g residueLeft residueRight U V a b d L H M _ y B s i t j q p n₀ π
    res.wk hl.wk hh.wk data.wk u.andE₁

#print axioms parameter_dvd
#print axioms common_translation
#print axioms listed_translation

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryMovingTrace
