import IPRADerivations.AnalyticNumberTheory.GRH.Euler.Reciprocal.RetainedPrincipalSquareCenter
import IPRADerivations.AnalyticNumberTheory.GRH.Euler.Reciprocal.NonrealEulerTwistedCorrection

/-! Nonvanishing at the original retained Taylor center, using the
actual three-factor Euler bound for a principal squared character.
Every ordinate bounded away from zero is admitted, and every requested
minimum sample precision can be paid. -/

set_option autoImplicit false
set_option maxHeartbeats 750000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPrincipalSquareMargin

open_ipra
open LeanProofs.IPRA.Analysis
open Products (fact)
open GeneratedExponentTables (count)
open GeneratedCharacterSquare (squareSourceDigit squareIndex square_index_lookup)
open GaussianRationalHorner (positive_product)
open GaussianRationalLowerBounds (lower)
open GaussianRationalReciprocal (bound_congr)
open NonrealEulerCorrectionCap (commonWeightClock)
open NonrealEulerCenterPayment (eulerCombination)
open NonrealEulerTwistedCorrection (principalSquare rowStage correction_cap)
open FactorialLevelEulerProduct (modulus)
open PrincipalFactorialEulerProduct (target)
open RetainedEulerCenterReadback (center lipschitz)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def localPrecision (requested q M : PTm n) :=
  let r := rowStage q (fact M)
  requested+(r+r+num 18)

private theorem retained_read (p M q o S H j E u v : PTm n) (hq : Γ ⊢[PRAAx] q ≐ succ (pred q))
    (hu : Γ ⊢[PRAAx] j*E ≐ u) (hv : Γ ⊢[PRAAx] (S*E)*H ≐ v) :
    let T := S*E
    Γ ⊢[PRAAx] RetainedEulerCenterReadback.correction p M q o S H j E ≐
      GaussianEulerCorrection.correction (modulus q M) (ChangedLevelNamedFactorTable.table p q (fact M) o (T+S) T u v T) := by
  intro T
  let m := quo (modulus q M) q
  have e : Γ ⊢[PRAAx] m ≐ fact M := Division.quo_eq_mul hq (.eqRefl _)
  change Γ ⊢[PRAAx] GaussianEulerCorrection.correction (q*m)
    (ChangedLevelNamedFactorTable.table p q m o (T+S) T (j*E) ((S*E)*H) T) ≐
    GaussianEulerCorrection.correction (q*fact M) (ChangedLevelNamedFactorTable.table p q (fact M) o (T+S) T u v T)
  ipra_congr (GaussianEulerCorrection.correction (var 0) (ChangedLevelNamedFactorTable.table (var 1) (var 2)
    (var 3) (var 4) (var 5) (var 6) (var 7) (var 8) (var 6)) : PTm 9)
    with [congrMul (.eqRefl q) e,.eqRefl p,.eqRefl q,e,.eqRefl o,.eqRefl (T+S),.eqRefl T,hu,hv]
    using [GaussianEulerCorrection.subst_correction,ChangedLevelNamedFactorTable.subst_table]

private theorem principal_twice (M q K p a T H j E : PTm n) :
    Γ ⊢[PRAAx] target q M K p a T ((two*j)*E) (T*(two*H)) T ≐
      target q M K p a T (two*(j*E)) (two*(T*H)) T := by
  unfold target
  ipra_congr (GaussianEulerCorrection.correction (var 0) (PrincipalPrimeFactorTable.table (var 1) (var 2)
    (var 3) (var 4) (var 5) (var 6) (var 7) (var 8) (var 6)) : PTm 9)
    with [.eqRefl (modulus q M),.eqRefl q,.eqRefl (fact M),.eqRefl K,.eqRefl p,.eqRefl a,.eqRefl T,
      (by ipra_ring),
      (by ipra_ring)]
    using [GaussianEulerCorrection.subst_correction,PrincipalPrimeFactorTable.subst_table]

private theorem joint_congr {A B B' C C' : PTm n} (b : Γ ⊢[PRAAx] B ≐ B') (c : Γ ⊢[PRAAx] C ≐ C') :
    Γ ⊢[PRAAx] eulerCombination A B C ≐ eulerCombination A B' C' := by
  ipra_congr (eulerCombination (var 0) (var 1) (var 2) : PTm 3) with [.eqRefl A,b,c]
    using [NonrealEulerProductFold.subst_eulerCombination]

/-- If the squared character is principal, every original ordinate of
absolute doubled height at least 1/R has a positive, computed center margin. -/
theorem principal_square_with (compact : Bool) (requested q o J J' S H j R : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (ho : Γ ⊢[PRAAx] lt o (count q)) (hc : Γ ⊢[PRAAx] principalSquare q o)
    (hS : Γ ⊢[PRAAx] le one S) (hj : Γ ⊢[PRAAx] le j (two*(S*H)))
    (hH : Γ ⊢[PRAAx] le H (J+num 8)) (hH' : Γ ⊢[PRAAx] le (two*H) (J'+num 8))
    (hR : Γ ⊢[PRAAx] le one R)
    (hord : Γ ⊢[PRAAx] le S (R*PrincipalPoleOrdinateFloor.height (two*j) (S*(two*H)))) :
    let E := RetainedPrincipalSquareCenter.shift compact q J J' H R
    let M := RetainedPrincipalSquareCenter.cutoffFor S E
    let g := localPrecision requested q M
    let t := g+RetainedPrincipalSquareCenter.observationFloor M q o S H j E
    Γ ⊢[PRAAx] lower (center t q o J S H j) (lipschitz q J) E := by
  intro E M g t
  let T := S*E
  let m := fact M
  let r := rowStage q m
  let p₀ := RetainedPrincipalSquareCenter.axisPhase g M E
  let p₂ := RetainedPrincipalSquareCenter.squarePhase g M q J' H S j E
  let p := RetainedPrincipalSquareCenter.tableClock g M q o J' S H j E
  let K := commonWeightClock p T
  have hE : Γ ⊢[PRAAx] le one E := RetainedPrincipalSquareCenter.shift_positive compact q J J' H R
  have hT := positive_product _ _ hS hE
  have budget : Γ ⊢[PRAAx] le (r+r+num 18) g := le_add_left _ _
  have later : Γ ⊢[PRAAx] le g p := le_trans (le_add_right g _) (le_add_right t _)
  have mesh : Γ ⊢[PRAAx] le (r+num 3) p₂ := le_trans
    (le_of_eq_add (d := r+num 15) (by ipra_ring)) (le_trans budget (le_add_right g _))
  have bounds := correction_cap true p q m o zero p₀ p₂ (T+S) T (j*E) (T*H) T T
    (Common.pos_of_one_le hq) ho hc hT hT (le_trans budget later) mesh
  have B := retained_read p M q o S H j E (j*E) (T*H) (Common.pos_of_one_le hq) (.eqRefl _) (.eqRefl _)
  have C := principal_twice M q K p₂ (T+S) T H j E (Γ := Γ)
  apply RetainedPrincipalSquareCenter.scheduled_with compact g q o J J' S H j R hq ho hS hj hH hH' hR hord
  exact bound_congr (joint_congr B C).eqSymm (.eqRefl _) (.eqRefl _) bounds

theorem principal_square (requested q o J J' S H j R : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (ho : Γ ⊢[PRAAx] lt o (count q)) (hc : Γ ⊢[PRAAx] principalSquare q o)
    (hS : Γ ⊢[PRAAx] le one S) (hj : Γ ⊢[PRAAx] le j (two*(S*H)))
    (hH : Γ ⊢[PRAAx] le H (J+num 8)) (hH' : Γ ⊢[PRAAx] le (two*H) (J'+num 8))
    (hR : Γ ⊢[PRAAx] le one R)
    (hord : Γ ⊢[PRAAx] le S (R*PrincipalPoleOrdinateFloor.height (two*j) (S*(two*H)))) :
    let E := RetainedPrincipalSquareCenter.stepDen q J J' H R
    let M := RetainedPrincipalSquareCenter.factorialCutoff q J J' H S R
    let g := localPrecision requested q M
    let t := g+RetainedPrincipalSquareCenter.observationFloor M q o S H j E
    Γ ⊢[PRAAx] lower (center t q o J S H j) (lipschitz q J) E :=
  principal_square_with false requested q o J J' S H j R hq ho hc hS hj hH hH' hR hord

def clock (compact : Bool) (q o J J' S H j R : PTm n) :=
  let E := RetainedPrincipalSquareCenter.shift compact q J J' H R
  let M := RetainedPrincipalSquareCenter.cutoffFor S E
  let r := rowStage q (fact M)
  (r+r+num 18)+RetainedPrincipalSquareCenter.observationFloor M q o S H j E

def centerClock (q o J J' S H j R : PTm n) := clock false q o J J' S H j R

/-- The center margin holds at every later original name observation. -/
theorem center_lower_with (compact : Bool) (t q o J J' S H j R : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (ho : Γ ⊢[PRAAx] lt o (count q)) (hc : Γ ⊢[PRAAx] principalSquare q o)
    (hS : Γ ⊢[PRAAx] le one S) (hj : Γ ⊢[PRAAx] le j (two*(S*H)))
    (hH : Γ ⊢[PRAAx] le H (J+num 8)) (hH' : Γ ⊢[PRAAx] le (two*H) (J'+num 8))
    (hR : Γ ⊢[PRAAx] le one R)
    (hord : Γ ⊢[PRAAx] le S (R*PrincipalPoleOrdinateFloor.height (two*j) (S*(two*H))))
    (ht : Γ ⊢[PRAAx] le (clock compact q o J J' S H j R) t) :
    Γ ⊢[PRAAx] lower (center t q o J S H j) (lipschitz q J) (RetainedPrincipalSquareCenter.shift compact q J J' H R) := by
  let E := RetainedPrincipalSquareCenter.shift compact q J J' H R
  let M := RetainedPrincipalSquareCenter.cutoffFor S E
  let c := clock compact q o J J' S H j R
  let extra := monus t c
  let r := rowStage q (fact M)
  let p := RetainedPrincipalSquareCenter.observationFloor M q o S H j E
  have result := principal_square_with compact extra q o J J' S H j R hq ho hc hS hj hH hH' hR hord
  have reindex : Γ ⊢[PRAAx] (extra+(r+r+num 18))+p ≐ c+extra := by
    change Γ ⊢[PRAAx] (extra+(r+r+num 18))+p ≐ ((r+r+num 18)+p)+extra
    ipra_ring
  have clock := reindex.eqTrans (eq_add_of_le ht).eqSymm
  exact GaussianRationalLowerBounds.lower_congr (congrAp2 RetainedTaylorEvaluationName.nameF clock (.eqRefl _))
    (.eqRefl _) (.eqRefl _) result

theorem center_lower (t q o J J' S H j R : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (ho : Γ ⊢[PRAAx] lt o (count q)) (hc : Γ ⊢[PRAAx] principalSquare q o)
    (hS : Γ ⊢[PRAAx] le one S) (hj : Γ ⊢[PRAAx] le j (two*(S*H)))
    (hH : Γ ⊢[PRAAx] le H (J+num 8)) (hH' : Γ ⊢[PRAAx] le (two*H) (J'+num 8))
    (hR : Γ ⊢[PRAAx] le one R)
    (hord : Γ ⊢[PRAAx] le S (R*PrincipalPoleOrdinateFloor.height (two*j) (S*(two*H))))
    (ht : Γ ⊢[PRAAx] le (centerClock q o J J' S H j R) t) :
    Γ ⊢[PRAAx] lower (center t q o J S H j) (lipschitz q J) (RetainedPrincipalSquareCenter.stepDen q J J' H R) :=
  center_lower_with false t q o J J' S H j R hq ho hc hS hj hH hH' hR hord ht

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPrincipalSquareMargin
