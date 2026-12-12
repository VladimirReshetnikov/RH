import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourRealCentre
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourRealMeshApart
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourRealRightProduct
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourRealStaticMargin

/-! The real lattice crosses one exactly. The static right-axis floor
pays the successor margin whenever the current abscissa exceeds one. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourRealAxisStep

open_ipra
open LeanProofs.IPRA.Analysis
open CountedDiskPrincipalSplitChart (reportSplitStage)
open FarRightSums (ordinals)
open GaussianCoefficientNameBounds (unit)
open GaussianRationalHorner (evaluate)
open GaussianRationalLowerBounds (lower lower_congr)
open GaussianRationalTranslation (evaluate_congr)
open GeneratedExponentTables (count)
open JoinNoGoOrder (lower_mono)
open KappaLinkCollar (marginIndex)
open MarginFamilyCharacterMargin (characterTable outer_at data_at size_at)
open MarginFamilyCharacters (charTableF charData charCap)
open MarginFamilyPropagation (familyTable family_table_at transferNum transferDen)
open MarginStepInduction (marginAt)
open PrincipalPrescribedCofinalComparison (cost)
open PrincipalTaylorPrescribedBudget (prescribedStage)
open QuadraticRightBoxGrid (centeredVertex)
open RealSegmentMargin (closeNum)
open RetainedTaylorEvaluationName (clock)
open RHContourRealCentre (centres denominator index index_split point_at)
open RHContourRealMeshApart (det numProgram denProgram)
open RHContourRealPath (scale scale_positive start steps)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem right_side (W C E H i : PTm n)
    (hE : Γ ⊢[PRAAx] le one E) (hC : Γ ⊢[PRAAx] le C E)
    (hi : Γ ⊢[PRAAx] lt i (steps W C E H))
    (right : Γ ⊢[PRAAx] lt (denominator W E H) (monus (index W E H) i)) :
    Γ ⊢[PRAAx] le (denominator W E H) (monus (index W E H) (succ i)) := by
  have before : Γ ⊢[PRAAx] lt i (index W E H) :=
    lt_of_lt_of_le hi (le_congr (.eqRefl _) (index_split W C E H hE hC).eqSymm (le_add_right _ _))
  exact Order.le_of_lt_succ (le_congr (.eqRefl _) (Common.monus_succ_of_lt before) right)

theorem high (W E H i : PTm n) (hW : Γ ⊢[PRAAx] le one W) :
    Γ ⊢[PRAAx] le (monus (index W E H) i) (num 4*denominator W E H) :=
  le_trans (Common.monus_le_self _ _)
    (by ipra_le! with [mul_le_mul_right (two*E*H) hW] using [index,denominator,scale,start])

theorem margin (q J k kp a D Gn B Ek S W E H : PTm 1) (L s i x : PTm n)
    (hq : Γ ⊢[PRAAx] le one (inst1 q x)) (hL : Γ ⊢[PRAAx] le (num 8) L)
    (hW : Γ ⊢[PRAAx] le one (inst1 W x)) (hE : Γ ⊢[PRAAx] le one (inst1 E x))
    (hH : Γ ⊢[PRAAx] le one (inst1 H x))
    (hD : Γ ⊢[PRAAx] le one (inst1 D x)) (hS : Γ ⊢[PRAAx] le one (inst1 S x))
    (hEk : Γ ⊢[PRAAx] le one (inst1 Ek x))
    (principalStage : Γ ⊢[PRAAx] inst1 kp x ≐ reportSplitStage (inst1 q x) (inst1 J x) L)
    (floorPaid : Γ ⊢[PRAAx] le (inst1 a x*RHContourRealRightProduct.denominator (inst1 q x) (inst1 J x))
      (inst1 D x))
    (hk : Γ ⊢[PRAAx] le (clock (marginIndex (inst1 q x) (inst1 J x))) (succ (inst1 k x)))
    (hs : Γ ⊢[PRAAx] le (clock s) (succ (inst1 k x)))
    (retainedPaid : Γ ⊢[PRAAx] le (num 8*RetainedMobiusRightStripLower.denominator
      (RHContourRealRightProduct.rate (inst1 q x) (inst1 J x))) (unit s))
    (principalPaid : Γ ⊢[PRAAx] le (cost (inst1 q x) (inst1 J x)*RightHalfFloorRight.floorDenominator
      (RHContourRealRightProduct.rate (inst1 q x) (inst1 J x)))
      (unit (prescribedStage (inst1 q x) (inst1 J x) L)))
    (right : Γ ⊢[PRAAx] le (denominator (inst1 W x) (inst1 E x) (inst1 H x))
      (monus (index (inst1 W x) (inst1 E x) (inst1 H x)) i)) :
    Γ ⊢[PRAAx] marginAt (det q J k kp (centres J W E H)) (numProgram q J a D Gn B Ek S)
      (denProgram D Ek S) i x := by
  let Q := inst1 q x
  let J₀ := inst1 J x
  let d := RHContourRealRightProduct.denominator Q J₀
  let V := denominator (inst1 W x) (inst1 E x) (inst1 H x)
  let m := monus (index (inst1 W x) (inst1 E x) (inst1 H x)) i
  let T := familyTable charTableF (ordinals (succ (count q))) (charData q J k kp) (succ (count q))
  let Num := transferNum (succ (count q)) one S (closeNum (num 16) q J B) Ek Gn S
  let Den := transferDen S Ek S
  have hV : Γ ⊢[PRAAx] le one V := by
    ipra_pos with [scale_positive _ _ _ hW hE hH] using [V,denominator]
  have raw := RHContourRealRightProduct.at_real Q J₀ (inst1 k x) L m V s hq hL hV right
    (high _ _ _ i hW) hk hs retainedPaid principalPaid
  have hden : Γ ⊢[PRAAx] le one (inst1 Den x) := by
    simp only [Den,MarginFamilyPropagation.transfer_den_at]
    ipra_pos with [hS,hEk]
  have hfloor : Γ ⊢[PRAAx] le one d := by
    ipra_pos with [hq,RetainedLocalAxisMargin.denominator_positive (Γ := Γ) Q]
      using [d,RHContourRealRightProduct.denominator,RHContourRealRightProduct.retainedDen,
        RHContourRealRightProduct.principalDen]
  apply RHContourRealStaticMargin.from_floor T a D Num Den (num 16) one S (pw (charCap q J) (succ (count q)))
    (centres J W E H) i x hD hden hS
  simp only [T,family_table_at,outer_at,data_at,size_at,point_at]
  change Γ ⊢[PRAAx] lower (evaluate (characterTable Q J₀ (inst1 k x) (inst1 kp x))
    (centeredVertex J₀ V zero m zero)) (inst1 a x) (inst1 D x)
  have paid : Γ ⊢[PRAAx] le (inst1 a x*d) (one*inst1 D x) := by
    ipra_le! with [floorPaid] using [d]
  have ample := lower_mono _ one d (inst1 a x) (inst1 D x) hfloor hD raw paid
  have dataRead : Γ ⊢[PRAAx] charData Q J₀ (inst1 k x) (reportSplitStage Q J₀ L) ≐
      charData Q J₀ (inst1 k x) (inst1 kp x) := by
    ipra_congr (charData (var 0) (var 1) (var 2) (var 3) : PTm 4)
      with [.eqRefl Q,.eqRefl J₀,.eqRefl (inst1 k x),principalStage.eqSymm]
  have read := congrAp3 (MarginFamilyTable.familyF charTableF)
    (.eqRefl (succ (count Q))) (.eqRefl (ordinals (succ (count Q)))) dataRead
  exact lower_congr (evaluate_congr read (.eqRefl _)) (.eqRefl _) (.eqRefl _) ample

#print axioms right_side
#print axioms margin

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourRealAxisStep
