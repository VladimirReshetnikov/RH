import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.TraceBoxTranslationIdentity
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumTranslationCodes

/-! # Ordinary support and character estimates for the whole residue list

The index bound is the only test on the translation. The explicit
identity index is in range even when the modulus shares prime
factors with the clearing factors. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 40000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumTracePrograms

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan.TraceBox
  (LevelData workingModulus working_base_positive digit_modulus_positive
    residueLeft residueRight translationCount translationIdentity translation_identity
    translationRep selectTranslation translation_pick)
open PrimeRemainderCofinalPrincipalLevel (cofinalBase windowWidth)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open PrincipalLevelComputedNorm (principalProduct)
open PrincipalLevelModulus (progressionModulus)
open PrincipalLevelOrder (piM)
open SpreadNeighborOrdinaryConductor (conductor)
open TerminalVacuumNegativeNorm (sixth)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def listedTranslation (f g : PTm 2) (U V a b L H M r y B s i t j q p n₀ : PTm n) (π : QT n) :=
  let P := conductor a b
  let K := workingModulus P (L*H) one M
  let N := translationCount (num 2310) P U V (sixth a b) L H K
  let v := translationRep (num 2310) P U V (sixth a b) L H K r
  lt (translationIdentity (num 2310) P U V (sixth a b) L H K) N ⋏
    (lt r N ⟶ commonResult f g residueLeft residueRight U V a b L H M v y B s i t j q p n₀ π)

theorem listed_translation (f g : PTm 2) (U V a b L H M r y B s i t j q p n₀ : PTm n)
    (π : QT n) (hl : Γ ⊢[PRAAx] le one L) (hh : Γ ⊢[PRAAx] le one H)
    (data : LevelData Γ (num 2310) (conductor a b) M (a+b+num 3) π) :
    Γ ⊢[PRAAx] listedTranslation f g U V a b L H M r y B s i t j q p n₀ π := by
  let T : PTm n := num 2310
  let P := conductor a b
  let K := workingModulus P (L*H) one M
  have hk := digit_modulus_positive _ _ _ data.conductor (Common.one_le_mul L H hl hh)
    (working_base_positive one M (le_refl _) data.positive)
  have d := translation_identity T P U V (sixth a b) L H K data.conductor hk
  let u := selectTranslation T P U V (sixth a b) L H K r
  let w := Ramanujan.TraceBox.wordLimit P K V
  have h := coded_translation f g U V a b L H M (quo u w) (rem u w) y B s i t j q p n₀ π hl hh data
  refine .andI d.andE₁ (.impI (h.wk.impE ?_))
  exact (translation_pick T P U V (sixth a b) L H K r Prf.hyp0).andE₂.andE₂.andE₁

theorem listed_translation_closed (S : Inputs) (w : PTm 1) (f g : PTm 2)
    (U V a b L H r y B s i t j q p n₀ : PTm 1) :
    let o := ordinaryInputs S
    let x := levelThreshold S w
    let Q := progressionModulus o.leftModulus o.twist x
    let m := cofinalBase o x w
    let v := windowWidth o x w
    ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 1
      (listedTranslation f g U V a b (succ L) (succ H) (principalProduct o.twist Q m v)
        r y B s i t j q p n₀ (piM o.twist Q m v)) :=
  closeUniv 1 (listed_translation f g U V a b _ _ _ r y B s i t j q p n₀ _
    (Common.one_le_succ L) (Common.one_le_succ H)
    (SpreadRamifiedIndex.level_data (ordinaryInputs S) (levelThreshold S w) w (num 2310) a b
      rfl ordinary_sources (le_refl _) ordinary_progression ordinary_constant))

#print axioms listed_translation
#print axioms listed_translation_closed

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumTracePrograms
