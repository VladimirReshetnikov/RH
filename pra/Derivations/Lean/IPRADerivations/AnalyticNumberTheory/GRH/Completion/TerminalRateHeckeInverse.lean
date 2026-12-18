import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateHeckeHeight
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateHeckeReserve
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateHeckeValues

/-! # The inverse Hecke price at the selected discriminant

The common chart absorbs the exact jet and unit columns in the signed
price. Twice the unused part of each main pair's ramified allowance is
available for a later change of scalar. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateHeckeBudget

open_ipra
open LeanProofs.IPRA.Analysis.GammaEulerMesh (factorial_positive)
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_of_eq')
open SignedPrimeHeight (bound)
open FinalLevelPlaceCount (fullCount cofinal_count_bounds)
open FinalLevelTargetPower (levelPower)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open PrimeWindowSupplyCofinal (cutoffWithSupply)
open PrimeWindowTowerFinalSubstitution (supplyThreshold)
open TerminalDeterminantProduct (primeMajorant)
open TerminalGainArchActualPrice (meshFloor horizonDemand)
open TerminalGainArchCofinal (level)
open TerminalGainCofinalSource (data)
open TerminalGainWeight (column)
open TerminalLocalHeight (Chart)
open TerminalOriginalGainTranspose (allUnits)
open TerminalRateClearing (denominator)
open TerminalRateDirection (amount jets)

variable {Γ : List (Fm PTm 1)}

def inverseSlack (k β N T : PTm 1) := monus (two*k*β) (two*k*N*T)

private theorem slack (k β N T : PTm 1) (h : Γ ⊢[PRAAx] le (num 10*N*T) β) :
    let η := inverseSlack k β N T
    Γ ⊢[PRAAx] le (k*β) η ⋏ le (η+two*k*N*T) (two*k*β) := by
  intro η
  have room : Γ ⊢[PRAAx] le (two*k*N*T) (two*k*β) := by
    ipra_le! with [mul_le_mul_left k h]
  have eq := eq_add_of_le room
  ipra_split! <;> ipra_le! with [eq,mul_le_mul_left k h] using [η,inverseSlack]

theorem scheduled_terms (s : Inputs) (x t B D M L : PTm 1)
    (left : s.leftModulus = num 18480) (right : s.rightModulus = one)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithSupply supplyThreshold s t) x)
    (div : Γ ⊢[PRAAx] dvd s.leftModulus (two*(s.twist+one)))
    (hB : Γ ⊢[PRAAx] le one B)
    (bounds : Γ ⊢[PRAAx] le one D ⋏ le D (TerminalRateSelected.limit s x))
    (mesh : Γ ⊢[PRAAx] le (meshFloor s x t) M)
    (horizon : Γ ⊢[PRAAx] le (M*horizonDemand s x t D) L) :
    let p := level s x t D
    let o := data s x t B p
    let K := denominator s x t B
    let E := levelPower (fullCount s.leftModulus x)
    let T := fact o.far*E*fact L
    let k := o.rank
    let n := quo k two
    let β := budget K T o.lifts k (TerminalAmountReserve.level s x t B)
    let J := fact o.far*jets s x t B D M L
    let P := E*allUnits o (column M L) o.far (var 0)
    let Δ := amount s x t B D M L
    let η := inverseSlack k β o.far T
    Γ ⊢[PRAAx] (k ≐ two*n) ⋏ P+Δ ≐ J ⋏ le (η+two*k*o.far*T) (two*k*β) ⋏
      le T (k*β) ⋏ le (k*β) η := by
  intro p o K E T k n β J P Δ η
  have places : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x :=
    le_trans (le_add_right _ _) (le_trans (le_add_right _ _) large)
  have six : Γ ⊢[PRAAx] dvd (num 6) s.leftModulus := by
    rw [left]
    exact dvd_of_eq' (w := num 3080) (Common.succ_pos (num 5)) (by ipra_ring)
  have count := cofinal_count_bounds s x t places srcF.andE₁ six
  have hE : Γ ⊢[PRAAx] le one E := Common.one_le_mul _ _ Common.one_le_two count.andE₁
  have hT : Γ ⊢[PRAAx] le one T := Common.one_le_mul _ _
    (Common.one_le_mul _ _ (factorial_positive o.far) hE) (factorial_positive L)
  have reserve := inverse_reserve s x t B p T right srcF srcG places hB hT
  have saved := slack k β o.far T reserve.andE₂.andE₁
  have gap := (TerminalRateDirection.at_discriminant s x t B D M L left srcF srcG large div
    hB bounds mesh horizon).andE₁
  exact .andI reserve.andE₁ (.andI gap
    (.andI saved.andE₂ (.andI reserve.andE₂.andE₂.andE₁ saved.andE₁)))

#print axioms scheduled_terms

theorem inverse_height (s : Inputs) (x t B D M L : PTm 1) (z : Chart)
    (A : InverseRows) (a : ZT 1) (R : ZB)
    (left : s.leftModulus = num 18480) (right : s.rightModulus = one)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithSupply supplyThreshold s t) x)
    (div : Γ ⊢[PRAAx] dvd s.leftModulus (two*(s.twist+one)))
    (hB : Γ ⊢[PRAAx] le one B)
    (bounds : Γ ⊢[PRAAx] le one D ⋏ le D (TerminalRateSelected.limit s x))
    (mesh : Γ ⊢[PRAAx] le (meshFloor s x t) M)
    (horizon : Γ ⊢[PRAAx] le (M*horizonDemand s x t D) L) :
    let p := level s x t D
    let o := data s x t B p
    let K := denominator s x t B
    let E := levelPower (fullCount s.leftModulus x)
    let T := fact o.far*E*fact L
    let V := scale o z K E M L
    let k := o.rank
    let n := quo k two
    let β := budget K T o.lifts k (TerminalAmountReserve.level s x t B)
    let J := fact o.far*jets s x t B D M L
    let P := E*allUnits o (column M L) o.far (var 0)
    let Δ := amount s x t B D M L
    let η := inverseSlack k β o.far T
    (Γ ⊢[PRAAx] A.tests V n o.lifts o.far T β J P) →
    (Γ ⊢[PRAAx] zle a (A.arch n o.lifts)) →
    (Γ ⊢[PRAAx] primeMajorant R (A.fees n o.lifts) V.N) →
    (Γ ⊢[PRAAx] le (k*β) η ⋏ bound V a R (inversePrice o.lifts o.far T k β Δ-ZT.ofNat η)) := by
  intro p o K E T V k n β J P Δ η rows real finite
  ipra_rcases scheduled_terms s x t B D M L left right srcF srcG large div hB bounds mesh horizon as
    ⟨even,gap,room,_,saved⟩
  exact .andI saved (inverse_of_rows (s := V) (M := M) (L := L) rfl
    A n o.lifts o.far T k β J P Δ η even gap room rows real finite)

#print axioms inverse_height

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateHeckeBudget
