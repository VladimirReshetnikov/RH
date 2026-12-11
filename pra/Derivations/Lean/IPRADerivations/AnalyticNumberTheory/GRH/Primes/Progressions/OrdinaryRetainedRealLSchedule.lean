import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryRetainedRealLBound
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryFactorialPrimeSupport
import IPRADerivations.Analysis.Polynomials.RootFinding.Adequacy.GaussianRootScheduleOrder
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.RSA

/-! The retained real L-value guard, the original factorial product,
and the common finite prime cutoff use compatible native clocks. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryRetainedRealLSchedule

open_ipra
open LeanProofs.IPRA.Analysis
open Products (fact)
open GaussianCoefficientNameBounds (unit)
open GaussianRationalHorner (qadd positive_product)
open GaussianRationalLowerBounds (lower)
open GaussianRationalMetric (bounded)
open GaussianRootSchedule (binaryLength)
open GaussianRootScheduleOrder (binary_length_mono)
open GaussianNameArithmetic (multiplyModulus)
open GeneratedExponentTables (count)
open FactorialLevelEulerProduct (modulus)
open ChangedLevelNamedEulerQuotient (sourceData correctionData correctionF)
open ChangedLevelNamedEulerStep (rawF)
open ChangedLevelNamedFactorTable (subst_table)
open OrdinaryInvolutionFactorialLog (retained_log factorLogSum)
open OrdinaryRetainedRealLBound (value_bounds real_raw_source)
open OrdinaryRealLLogBounds (logCap log_bounded)
open CountedDiskMercatorRadialTelescope (logSample)
open PrimeWindowNearOneRawBound (growthRadius growthCap)
open PrimeWindowFixedConductorGuard (threshold)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def valueClock (r q M o B : PTm n) :=
  let x := sourceData q o (succ B) B zero zero B one (num 16)
  let f := correctionData q (modulus q M) o (succ B) B zero zero B
  GaussianFastValueCut.exponent (multiplyModulus rawF correctionF x f) r

def tableClock (r q M o B : PTm n) :=
  ChangedLevelCorrectionName.clock (valueClock r q M o B) q (fact M)

theorem quotient_is_factorial (q M : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] quo (modulus q M) q ≐ fact M :=
  (congrAp2 quoF (.eqRefl _) (Common.mul_one_right q).eqSymm).eqTrans
    ((Division.quo_mul_mul (Prf.eqRefl one) (Common.pos_of_one_le hq)).eqTrans
      (AnalyticNumberTheory.RSA.quo_one (fact M)))

/-- The named table reserves a full binary length of the prime cutoff
beyond its input precision. -/
theorem retiming_floor (r q M o B : PTm n) (hq : Γ ⊢[PRAAx] le one q) (hM : Γ ⊢[PRAAx] le q M) :
    Γ ⊢[PRAAx] le (r+binaryLength (succ M)) (tableClock r q M o B) := by
  let t := valueClock r q M o B
  let N := succ (q*fact M)
  let radius : PTm n := ChangedLevelEulerFactorName.radius
  let budget := GaussianUniformSampledProductName.budget N radius
  have large : Γ ⊢[PRAAx] le (succ M) N :=
    Order.succ_le_succ (OrdinaryFactorialPrimeSupport.cutoff_le q M hq (le_trans hq hM))
  have hRadius : Γ ⊢[PRAAx] le one radius := le_add_right _ _
  have Bnd : Γ ⊢[PRAAx] le (succ M) budget :=
    le_trans large (le_congr (Common.mul_one_right N) (.eqRefl _) (mul_le_mul_left N (pw_one_le hRadius N)))
  have left : Γ ⊢[PRAAx] le r t := le_add_right _ _
  have right : Γ ⊢[PRAAx] le (binaryLength (succ M)) (GaussianFastValueCut.normalizer budget) :=
    le_trans (binary_length_mono Bnd) (le_add_right _ _)
  exact Common.add_le_add left right

/-- At real part (1+1/B), the same original strided sample has a
uniform log cap and a paid factorial correction identity. -/
theorem scheduled_retained (p r q M o J B X : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hX : Γ ⊢[PRAAx] le one X) (hThreshold : Γ ⊢[PRAAx] le (threshold q J) X)
    (hXB : Γ ⊢[PRAAx] le X B) (hGrowth : Γ ⊢[PRAAx] le (growthRadius q one) B)
    (hr : Γ ⊢[PRAAx] le (OrdinaryRetainedRealLBound.rawClock q X+num 16) r)
    (hM : Γ ⊢[PRAAx]
      le (RawCharacterFractionalLogTail.stage (RawCharacterFractionalLogName.tailIndex r zero B) zero B) M) :
    let Q := modulus q M
    let t := valueClock r q M o B
    let c := tableClock r q M o B
    let Z := ChangedLevelNamedFactorTable.table c q (fact M) o (succ B) B zero zero B
    let W := OrdinaryRetainedRealLBound.rawValue t q o B
    Γ ⊢[PRAAx] lower W one (two*X) ⋏
      bounded (logSample p W) (logCap (growthCap q one) (two*X)) one ⋏
      bounded (qadd (logSample p W) (factorLogSum p Q Z))
        (num 48*unit p+(num 72+num 5*succ Q)*unit r) (unit r*unit p) := by
  intro Q t c Z W
  let m := quo Q q
  let d := ChangedLevelCorrectionName.clock t q m
  let Z' := ChangedLevelNamedFactorTable.table d q m o (succ B) B zero zero B
  have hB := le_trans hX hXB
  have rLate : Γ ⊢[PRAAx] le r t := le_add_right _ _
  have h16 : Γ ⊢[PRAAx] le (num 16) r := le_trans (le_add_left _ _) hr
  have hRead : Γ ⊢[PRAAx] le (OrdinaryRetainedRealLBound.rawClock q X) t :=
    le_trans (le_trans (le_add_right _ _) hr) rLate
  have bounds := value_bounds t q o J B X hq ho hX hThreshold hXB hGrowth hRead
  have hA := positive_product _ _ Common.one_le_two hX
  have logBound := log_bounded p W (growthCap q one) (two*X) hA bounds.andE₁ bounds.andE₂
  have hTable : Γ ⊢[PRAAx] le (num 16) d := le_trans (le_trans h16 rLate) (le_add_right _ _)
  have margins := OrdinaryEulerFactorMargins.retained_margins d q m o (succ B) B B hq ho hB
    (le_succ_self B) hB hTable
  have eM := quotient_is_factorial q M hq
  have eQ : Γ ⊢[PRAAx] q*m ≐ Q := congrMul (.eqRefl _) eM
  have eClock : Γ ⊢[PRAAx] d ≐ c := by
    change Γ ⊢[PRAAx] ChangedLevelCorrectionName.clock t q (quo (modulus q M) q) ≐
      ChangedLevelCorrectionName.clock t q (fact M)
    ipra_congr (ChangedLevelCorrectionName.clock (var 0) (var 1) (var 2) : PTm 3)
      with [Prf.eqRefl t, Prf.eqRefl q, eM] using [ChangedLevelCorrectionName.subst_clock]
  have eTable : Γ ⊢[PRAAx] Z' ≐ Z := by
    ipra_congr (ChangedLevelNamedFactorTable.table (var 0) (var 1) (var 2) (var 3) (var 4)
      (var 5) zero zero (var 6) : PTm 7)
      with [eClock, Prf.eqRefl q, eM, Prf.eqRefl o, Prf.eqRefl (succ B), Prf.eqRefl B, Prf.eqRefl B]
      using [subst_table]
  have raw := retained_log r p M q o (succ B) B zero zero B one (num 16) (two*X) (num 4)
    (real_raw_source q o B hq ho hB) (le_refl _) hM
    (le_trans (by ipra_le! : Γ ⊢[PRAAx] le (num 3) (num 16)) h16) hA (by ipra_le!) bounds.andE₁ margins
  have changeTable : Γ ⊢[PRAAx] factorLogSum p (q*m) Z' ≐ factorLogSum p Q Z := by
    unfold factorLogSum CountedDiskProductLogFold.logSum
    exact GaussianRationalFiniteSum.sum_index_congr _ (congrSucc eQ) (congrPairT (.eqRefl _) (congrPairT eQ eTable))
  have pay : Γ ⊢[PRAAx] num 48*unit p+(num 72+num 5*succ (q*m))*unit r ≐
      num 48*unit p+(num 72+num 5*succ Q)*unit r :=
    congrAdd (.eqRefl _) (congrMul (congrAdd (.eqRefl _) (congrMul (.eqRefl _) (congrSucc eQ))) (.eqRefl _))
  exact .andI bounds.andE₁ (.andI logBound
    (GaussianRationalReciprocal.bound_congr (GaussianRationalSyntheticDivision.qadd_congr (.eqRefl _) changeTable)
      pay (.eqRefl _) raw))

#print axioms scheduled_retained
#print axioms retiming_floor

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryRetainedRealLSchedule
