import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryMovingRepresentative
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryMovingTranslationInput

/-! # Reading support and phase from the computed translation index

The masks are arbitrary programs on the slot and the rank. Replacing
the two point matrices by their listed pair leaves these arguments
unchanged. A single entry serves every pair of shell addresses. -/

set_option autoImplicit false
set_option maxHeartbeats 4700000
set_option maxRecDepth 67000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryMovingTrace

open_ipra
open LeanProofs.IPRA.Analysis.CyclotomicFrame (rankMask targetField sourceField)
open OrdinaryTraceOrder (binaryIndex ternaryIndex)
open OrdinaryTwistParameter (coefficient)
open Ramanujan.TraceBox (workingModulus working_base_positive digit_modulus_positive
  targetPoint sourcePoint translationIndex translationRep translationCount residueLeft residueRight
  sameOperators translated_operator_congr rank_masks)
open SpreadNeighborOrdinaryConductor (conductor)
open TerminalVacuumNegativeNorm (sixth)

variable {Γ : List (Fm PTm 1)} {F G : PTm 2} {d X U V D R t u M : PTm 1} {π : QT 1}

def pointComparison (F G f g : PTm 2) (d X U V D t R u M y s i v j q p : PTm 1) (π : QT 1) :=
  let a := succ (binaryIndex X)
  let b := ternaryIndex X
  let P := conductor a b
  let T := coefficient d
  let L := readerScale F X U D t
  let H := readerScale G X V R u
  let K := workingModulus P (L*H) one M
  let x := readerPair X U V D t R u
  let r := translationIndex (targetPoint F) (sourcePoint G) T P U V (sixth a b) L H K x
  let w := translationRep T P U V (sixth a b) L H K r
  let l := rankMask f targetField
  let h := rankMask g sourceField
  lt r (translationCount T P U V (sixth a b) L H K) ⋏
    sameOperators l h (targetPoint F) (sourcePoint G) residueLeft residueRight T P U V
      (sixth a b) K x w ⋏
    comparison l h (targetPoint F) (sourcePoint G) residueLeft residueRight U V a b d (L*H) M
      x w y s i v j q p π

theorem representative_of_evaluation (f g : PTm 2) (p : PTm 1) {y B s i v j q r n₀ : PTm 1}
    (data : traceLevel Γ d X M π)
    (h : Γ ⊢[PRAAx] pointEvaluation F G (rankMask f targetField) (rankMask g sourceField)
      d X U V D t R u M y B s i v j q r n₀ π) :
    Γ ⊢[PRAAx] pointComparison F G f g d X U V D t R u M y s i v j q p π := by
  let a := succ (binaryIndex X)
  let b := ternaryIndex X
  let P := conductor a b
  let L := readerScale F X U D t
  let H := readerScale G X V R u
  have hc := Common.one_le_mul L H (reader_scale_positive (Γ := Γ) F X U D t)
    (reader_scale_positive G X V R u)
  have hk := digit_modulus_positive P _ _ data.conductor hc
    (working_base_positive one M (le_refl _) data.positive)
  have op := translated_operator_congr _ _ _ _ _ _ _ _ _ _ _ _ _ _ data.conductor hk
    (rank_masks f g _ _ _ _ _ _ _ _) h.andE₁.andE₂.andE₂.andE₂
  exact .andI h.andE₁.andE₁ (.andI op
    (compare_translation _ _ _ _ _ _ U V a b d L H M _ _ y B s i v j q p r n₀ π
      hc data op h.andE₂.andE₁ h.andE₂.andE₂))

#print axioms representative_of_evaluation

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryMovingTrace
