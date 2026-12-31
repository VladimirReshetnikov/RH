import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryCyclotomicPointFactors
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryMovingTranslation
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryMovingTranslationLevel

/-! # Evaluating the translation of two moving points

Both the original pair and its indexed residue representative satisfy
the support and character tests at the same precision. The index
records the regular actions at the chosen modulus. -/

set_option autoImplicit false
set_option maxHeartbeats 4600000
set_option maxRecDepth 69000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryMovingTrace

open_ipra
open OrdinaryTraceOrder (binaryIndex ternaryIndex level_conductor)
open OrdinaryTwistParameter (coefficient)
open Ramanujan.TraceBox (LevelData unitaryFactors subst_unitaryFactors workingModulus
  digit_modulus_positive working_base_positive translationIndex translationRep residueLeft residueRight
  targetPoint sourcePoint listedActions listed_actions)
open SpreadNeighborOrdinaryConductor (conductor)
open TerminalVacuumNegativeNorm (sixth)

variable {Γ : List (Fm PTm 1)} {F G : PTm 2} {d X U V D R t u M : PTm 1} {π : QT 1}

def pointEvaluation (F G f g : PTm 2) (d X U V D t R u M y B s i v j q p n₀ : PTm 1) (π : QT 1) :=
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
  let test := fun A C z => commonResult f g A C U V a b d L H M z y B s i v j q p n₀ π
  listedActions (targetPoint F) (sourcePoint G) T P U V (sixth a b) L H K x ⋏
    test (targetPoint F) (sourcePoint G) x ⋏ test residueLeft residueRight w

theorem point_evaluation (f g : PTm 2) (y B s i v j q p n₀ : PTm 1)
    (res : Γ ⊢[PRAAx] rem d (num 18480) ≐ num 9239)
    (a₁ : Γ ⊢[PRAAx] movingPoint F d X U D t) (a₂ : Γ ⊢[PRAAx] movingPoint G d X V R u)
    (data : let a := succ (binaryIndex X); let b := ternaryIndex X
            LevelData Γ (coefficient d) (conductor a b) M (a+b+num 3) π) :
    Γ ⊢[PRAAx] pointEvaluation F G f g d X U V D t R u M y B s i v j q p n₀ π := by
  let a := succ (binaryIndex X)
  let b := ternaryIndex X
  let P := conductor a b
  let L := readerScale F X U D t
  let H := readerScale G X V R u
  let K := workingModulus P (L*H) one M
  have hl := reader_scale_positive (Γ := Γ) F X U D t
  have hh := reader_scale_positive (Γ := Γ) G X V R u
  have hk := digit_modulus_positive P _ _ data.conductor (Common.one_le_mul L H hl hh)
    (working_base_positive one M (le_refl _) data.positive)
  have unit := moving_factors (sixth a b) K res a₁ a₂
  ipra_rw [← level_conductor X] at unit using [subst_unitaryFactors]
  have list := listed_actions data.conductor hk unit
  exact .andI list (.andI
    (common_translation f g _ _ U V a b d L H M _ y B s i v j q p n₀ π res hl hh data unit)
    (common_translation f g _ _ U V a b d L H M _ y B s i v j q p n₀ π res hl hh data
      list.andE₂.andE₂.andE₁))

#print axioms point_evaluation

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryMovingTrace
