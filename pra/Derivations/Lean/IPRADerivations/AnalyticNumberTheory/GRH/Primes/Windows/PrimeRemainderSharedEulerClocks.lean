import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderSharedScanSchedule
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderFixedGapMesh

/-! The actual cutoff fixes the later Euler stage and one common root
floor for both the literal prime comparison and the chosen chart. -/

set_option autoImplicit false
set_option maxHeartbeats 510000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderSharedEulerClocks

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.AnalyticNumberTheory.PsiModulus (le_fact)
open GammaEulerConstantName (mesh mesh_positive subst_mesh)
open CharacterRootPhaseCutoffs (phasePrecisionFloor subst_phasePrecisionFloor)
open GaussianCoefficientNameBounds (unit subst_unit)
open GaussianRootSchedule (subst_binaryLength)
open PrimeRemainderFixedGapMesh (logClock)
open PrimeRemainderLegendreSampleReadback (twistPhaseClock)
open PrimeRemainderLocalMeshOperands (subst_meshBase)
open PrimeRemainderRationalEntrySchedule (entryPrecision rootPrice rootPrecision root_precision_payment)
open PrimeRemainderSharedScanSchedule (chartPrimePrecision sharedRatio)
open PrimeRemainderVariableFiniteEulerName (realRootClock)
open PrimeRemainderZerothGridSchedule (cutoffExponent)
open PrincipalRightVaryingMomentName (momentClock subst_momentClock)
open RetainedCharacterColumnCancellation (relativeColumnPrecision subst_relativeColumnPrecision)
open RetainedVaryingEulerLogRecurrence (subst_namedClock)
open SignedGammaWindowSelection.Grid (scalarAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The harmonic stage pays the actual finite window plus both
character phase requirements. -/
def laterLogClock (q d a Q X u e pMin : PTm n) : PTm n :=
  logClock u a Q X + (twistPhaseClock d e + (phasePrecisionFloor (relativeColumnPrecision q e)+pMin))

/-- The independent later root clock also pays the chart's principal
Euler moment. -/
def laterRootFloor (A b C e u fMin : PTm n) : PTm n :=
  momentClock u A zero + (rootPrecision b C e + fMin)

/-- A source input program for the shared Euler log clock reads the
same scalar clock used in the finite comparison. -/
theorem later_log_at (q d a Q X u e pMin : PTm 1) (x : PTm n) :
    scalarAt (laterLogClock q d a Q X u e pMin) x =
      laterLogClock (scalarAt q x) (scalarAt d x) (scalarAt a x) (scalarAt Q x)
        (scalarAt X x) (scalarAt u x) (scalarAt e x) (scalarAt pMin x) := by
  simp only [scalarAt,laterLogClock,logClock,subst_namedClock,subst_momentClock,subst_meshBase,
    subst_relativeColumnPrecision,twistPhaseClock,subst_phasePrecisionFloor,CharacterHalfTurnReadback.halfTurnClock,
    RawExponentTableProgram.subst_totientT,CharacterCyclicRootMultiplication.cyclicProductBudget,
    CharacterRootWrappedProduct.wrapBudget,CharacterRootPhaseCutoffs.productBudget,
    CharacterRootQuarterFactors.separationFactor,CharacterRootQuarterProduct.fourthPowerBudget,
    CharacterRootQuarterSeparation.halfTurnDenominator,CharacterRootQuarterSeparation.halfTurnPrecision,
    subst_binaryLength,PTm.subst_num,PTm.subst_mul,PTm.subst_add,PTm.subst_succ,PTm.subst_zero,subst_ap2,pw]

theorem later_root_floor_at (A b C e u fMin : PTm 1) (x : PTm n) :
    scalarAt (laterRootFloor A b C e u fMin) x =
      laterRootFloor (scalarAt A x) (scalarAt b x) (scalarAt C x) (scalarAt e x)
        (scalarAt u x) (scalarAt fMin x) := by
  simp only [scalarAt,laterRootFloor,rootPrecision,rootPrice,subst_binaryLength,subst_momentClock,
    subst_unit,PTm.subst_add,PTm.subst_mul,PTm.subst_succ,PTm.subst_zero,pw,subst_ap2]

/-- The same later finite observation and root floor pay both analytic
links at every fine vertex. The actual cutoff is chosen before p. -/
theorem shared_euler_clocks (q d a Q K W demand X u pMin fMin m : PTm n) :
    let A := pw a (num 3)
    let D := pw Q (succ K)
    let b := A*Q
    let w := chartPrimePrecision A D
    let R := sharedRatio A W D demand
    let C := unit (cutoffExponent A R)
    let e := entryPrecision (succ w) C
    let p := laterLogClock q d a Q X u e pMin
    let floor := laterRootFloor A b C e u fMin
    let c := p+num 552
    Γ ⊢[PRAAx] le pMin p ⋏ le fMin floor ⋏ le (logClock u a Q X) p ⋏
      le (momentClock u A zero) floor ⋏ le (twistPhaseClock d e) c ⋏
      le (phasePrecisionFloor (relativeColumnPrecision q e)) c ⋏
      le (rootPrecision b C e) floor ⋏
      le (rootPrice b C e) (unit (realRootClock X floor p b m)) := by
  intro A D b w R C e p floor c
  let L := logClock u a Q X
  let A₁ := twistPhaseClock d e
  let A₂ := phasePrecisionFloor (relativeColumnPrecision q e)
  let P := momentClock u A zero
  let F := rootPrecision b C e
  have phases : Γ ⊢[PRAAx] le (A₁+(A₂+pMin)) p := le_add_left _ _
  have relative : Γ ⊢[PRAAx] le (A₂+pMin) p := le_trans (le_add_left _ _) phases
  have requested : Γ ⊢[PRAAx] le pMin p := le_trans (le_add_left _ _) relative
  have root : Γ ⊢[PRAAx] le (F+fMin) floor := le_add_left _ _
  have requestedRoot : Γ ⊢[PRAAx] le fMin floor := le_trans (le_add_left _ _) root
  have log : Γ ⊢[PRAAx] le L p := le_add_right _ _
  have moment : Γ ⊢[PRAAx] le P floor := le_add_right _ _
  have phase : Γ ⊢[PRAAx] le A₁ c :=
    le_trans (le_add_right _ _) (le_trans phases (le_add_right _ _))
  have column : Γ ⊢[PRAAx] le A₂ c :=
    le_trans (le_add_right _ _) (le_trans relative (le_add_right _ _))
  have rootFloor : Γ ⊢[PRAAx] le F floor := le_trans (le_add_right _ _) root
  refine .andI requested (.andI requestedRoot (.andI log (.andI moment (.andI phase (.andI column ?_)))))
  exact .andI rootFloor (root_precision_payment b C e X floor p m rootFloor)

/-- The common harmonic denominator is chosen after the actual coarse
denominator and Euler log stage have been fixed. -/
def laterHarmonicHorizon (p S C D LMin : PTm n) : PTm n :=
  let M := mesh p
  M*succ S+(M*pw two (two*(two*C))+(D+LMin))

theorem later_harmonic_at (p S C D LMin : PTm 1) (x : PTm n) :
    scalarAt (laterHarmonicHorizon p S C D LMin) x =
      laterHarmonicHorizon (scalarAt p x) (scalarAt S x) (scalarAt C x) (scalarAt D x) (scalarAt LMin x) := by
  simp only [scalarAt,laterHarmonicHorizon,subst_mesh,PTm.subst_add,PTm.subst_mul,
    PTm.subst_succ,PTm.subst_zero,pw,subst_ap2]

/-- The same factorial horizon pays the original harmonic slope,
the cutoff weights, their coefficient mass, and center rounding. -/
theorem harmonic_horizon_payments (p S C D LMin : PTm n) :
    let M := mesh p
    let L := laterHarmonicHorizon p S C D LMin
    Γ ⊢[PRAAx] le LMin L ⋏ le one M ⋏ le (M*succ S) L ⋏ le (M*C) L ⋏
      le (M*pw two (two*(two*C))) L ⋏ le D (fact L) := by
  intro M L
  let G := M*pw two (two*(two*C))
  have first : Γ ⊢[PRAAx] le (G+(D+LMin)) L := le_add_left _ _
  have tail : Γ ⊢[PRAAx] le (D+LMin) L := le_trans (le_add_left _ _) first
  have independent : Γ ⊢[PRAAx] le LMin L := le_trans (le_add_left _ _) tail
  have pos : Γ ⊢[PRAAx] le one M := mesh_positive p
  have slope : Γ ⊢[PRAAx] le (M*succ S) L := le_add_right _ _
  have arithmetic : Γ ⊢[PRAAx] le G L := le_trans (le_add_right _ _) first
  have expo : Γ ⊢[PRAAx] le C (two*(two*C)) := le_of_eq_add (d := num 3*C) (by ipra_ring)
  have cutoff : Γ ⊢[PRAAx] le (M*C) L :=
    le_trans (mul_le_mul_left M
      (le_trans (le_trans (le_succ_self C) (RationalClosure.succ_le_two_pow C))
        (pw_le_pw_exp Common.one_le_two expo))) arithmetic
  have rounding : Γ ⊢[PRAAx] le D (fact L) :=
    le_trans (le_trans (le_add_right _ _) tail) (le_fact L)
  exact .andI independent (.andI pos (.andI slope (.andI cutoff (.andI arithmetic rounding))))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderSharedEulerClocks
