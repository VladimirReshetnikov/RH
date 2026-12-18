import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Factorization.FactorialPrimeRange
import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.RationalRatioSupport
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateHeckeFlatSize
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateHeckeNormInputs

/-! # Use the empty-row multiplier in the indexed norm readings

Each main pair uses its own half-rank in the empty-row denominator.
After cancelling the denominator, only primes below the tested
range may divide the main numerator. A single factorial raised to
the numerator covers every multiplicity. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateHeckeBudget

open_ipra
open LeanProofs.IPRA.Analysis.RationalValueClearing (ratio_support ratio_support_of_le)
open FactorialSupport (ratioBelow dvd_of_ratio)
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Simultaneous (total_pos subst_total)
open FinalLevelPlaceCount (fullCount)
open PrimeRemainderAdmissibleRanks (auxiliaryRank)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderCofinalPrincipalLevel (cofinalBase)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open SignedGammaWindowSelection.Grid (scalarAt)
open SignedPrimeHeight (Scale atIndex at_index indexed floorReadings)

variable {Γ : List (Fm PTm 1)}

def NormInput.flat (A : NormInput) (s : Inputs) (x q p : PTm 1) :=
  let idx := fun t => atIndex (atIndex t)
  flatFactor (idx q) (idx p) (idx (auxiliaryRank x)) (idx (fullCount s.leftModulus x)) A.halfRank

theorem NormInput.flat_bounds (A : NormInput) (s : Inputs) (x t q p m n : PTm 1)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x)
    (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (qwin : Γ ⊢[PRAAx] le q (pw (cofinalBase s x t) (num 11)))
    (pwin : Γ ⊢[PRAAx] le p (pw (cofinalBase s x t) (num 11))) :
    let idx := fun t => atIndex (atIndex t)
    let Δ := indexed (indexed Γ m) (atIndex n)
    let H := A.flat s x q p
    (Δ ⊢[PRAAx] le A.halfRank (idx (auxiliaryRank x))) →
    (Δ ⊢[PRAAx] le one H ⋏ le H (pw two (idx (pw x (num 34))))) := by
  intro idx Δ H hz
  let r := idx (auxiliaryRank x)
  let f := idx (fullCount s.leftModulus x)
  have pair : Δ ⊢[PRAAx] le two (idx q) ⋏ le two (idx p) := by
    simpa only [Δ,idx,atIndex,scalarAt,Fm.subst_and,subst_le,two,one,PTm.subst_succ,PTm.subst_zero]
      using at_index (atIndex n) (at_index m (.andI hq hp))
  have hi : Δ ⊢[PRAAx] le (flatFactor (idx q) (idx p) r f r) (pw two (idx (pw x (num 34)))) := by
    have fit := flat_fits s x t q p (auxiliaryRank x) srcF srcG large hq hp qwin pwin (le_refl _)
    simpa only [Δ,idx,r,f,flatFactor,atIndex,scalarAt,subst_total,subst_le,pw,subst_ap2,
      PTm.subst_mul,PTm.subst_num,two,one,PTm.subst_succ,PTm.subst_zero]
      using at_index (atIndex n) (at_index m fit.andE₂)
  have pos := Common.one_le_mul _ _ (le_trans Common.one_le_two pair.andE₁)
    (le_trans Common.one_le_two pair.andE₂)
  exact .andI (Common.one_le_mul _ _ (total_pos _ _ pair.andE₁ pair.andE₂)
    (pw_one_le pos _)) (le_trans (mul_le_mul_left _
      (pw_le_pw_exp pos (mul_le_mul_left (num 8*f) hz))) hi)

def NormInput.flatTestsWith (A : NormInput) (s : Inputs) (x q p : PTm 1) (S : Scale)
    (u b w Y M L V E R : PTm 1) (support : Fm PTm 1) :=
  let idx := fun t => atIndex (atIndex t)
  let j := succ (fstT (sndT (var 0 : PTm 1)))
  let r := idx (auxiliaryRank x)
  let f := idx (fullCount s.leftModulus x)
  let T := S.index.index
  let J := idx Y*mainJets A.marked A.rest (idx u) f (var 0) A.halfRank (idx M) (idx L) (idx E) (idx V)
  le A.halfRank r ⋏ weightFloor A.marked (idx u) (var 0) (idx b) j r ⋏
    weightFloor A.rest (monus f (idx u)) (var 0) (idx w) j r ⋏
    normTest A.emptyNum A.emptyDen A.mainNum A.mainDen (T.U*T.F) f J (succ R) ⋏
    dvd A.emptyDen (A.flat s x q p*A.emptyNum) ⋏ floorReadings T A.values A.mainNum A.mainDen ⋏
    support

def NormInput.flatTests (A : NormInput) (s : Inputs) (x q p : PTm 1) (S : Scale)
    (u b w Y M L V E R : PTm 1) :=
  A.flatTestsWith s x q p S u b w Y M L V E R (lt A.mainNum S.index.index.N)

def NormInput.supportedTests (A : NormInput) (s : Inputs) (x q p : PTm 1) (S : Scale)
    (u b w Y M L V E R : PTm 1) :=
  A.flatTestsWith s x q p S u b w Y M L V E R
    (ratioBelow A.mainNum A.mainDen S.index.index.N)

theorem NormInput.flat_readings (A : NormInput) (s : Inputs) (x t q p m n : PTm 1)
    (S : Scale) (u b w Y M L V E R : PTm 1)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x)
    (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (qwin : Γ ⊢[PRAAx] le q (pw (cofinalBase s x t) (num 11)))
    (pwin : Γ ⊢[PRAAx] le p (pw (cofinalBase s x t) (num 11))) :
    let Δ := indexed (indexed Γ m) (atIndex n)
    (Δ ⊢[PRAAx] A.flatTests s x q p S u b w Y M L V E R) →
    (Δ ⊢[PRAAx] A.readings S u (fullCount s.leftModulus x) b w (auxiliaryRank x)
      (pw x (num 34)) Y M L V E (A.flat s x q p) (succ R) A.mainNum one) := by
  intro Δ h
  dsimp only [flatTests,flatTestsWith] at h
  ipra_rcases h as ⟨hz,marked,rest,norm,div,read,cut⟩
  have fit := A.flat_bounds s x t q p m n srcF srcG large hq hp qwin pwin hz
  have cover := ratio_support_of_le A.mainDen norm.andE₂.andE₁ norm.andE₂.andE₂.andE₁ div (le_refl _)
  exact .andI hz (.andI marked (.andI rest (.andI fit.andE₁ (.andI fit.andE₂
    (.andI (Common.one_le_succ R) (.andI norm (.andI div (.andI read (.andI cut cover)))))))))

theorem NormInput.supported_readings (A : NormInput) (s : Inputs) (x t q p m n : PTm 1)
    (S : Scale) (u b w Y M L V E R : PTm 1)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x)
    (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (qwin : Γ ⊢[PRAAx] le q (pw (cofinalBase s x t) (num 11)))
    (pwin : Γ ⊢[PRAAx] le p (pw (cofinalBase s x t) (num 11))) :
    let Δ := indexed (indexed Γ m) (atIndex n)
    (Δ ⊢[PRAAx] le one S.index.index.N) →
    (Δ ⊢[PRAAx] A.supportedTests s x q p S u b w Y M L V E R) →
    (Δ ⊢[PRAAx] A.readings S u (fullCount s.leftModulus x) b w (auxiliaryRank x)
      (pw x (num 34)) Y M L V E (A.flat s x q p) (succ R) (pred S.index.index.N) A.mainNum) := by
  intro Δ hn h
  dsimp only [supportedTests,flatTestsWith] at h
  ipra_rcases h as ⟨hz,marked,rest,norm,div,read,range⟩
  have fit := A.flat_bounds s x t q p m n srcF srcG large hq hp qwin pwin hz
  have hc := norm.andE₂.andE₂.andE₁
  have hd := norm.andE₂.andE₂.andE₂.andE₁
  have cover := ratio_support norm.andE₂.andE₁ hc div (dvd_of_ratio hc hd hn range)
  have cut := Common.pred_lt (Common.pos_of_one_le hn)
  exact .andI hz (.andI marked (.andI rest (.andI fit.andE₁ (.andI fit.andE₂
    (.andI (Common.one_le_succ R) (.andI norm (.andI div (.andI read (.andI cut cover)))))))))

#print axioms NormInput.supported_readings
#print axioms NormInput.flat_bounds
#print axioms NormInput.flat_readings

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateHeckeBudget
