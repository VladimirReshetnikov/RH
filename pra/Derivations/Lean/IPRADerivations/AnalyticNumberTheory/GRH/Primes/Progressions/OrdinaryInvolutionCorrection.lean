import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourCorrectionCentre
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourCorrectionPrefix
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourInitialShares
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryInvolutionInitialAgreement

/-! Fix the real continuation program. The correction table uses
only panels before the signed weights become nonnegative. Its
degree is fixed at the first stage of the backward schedule. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionQueryRule.Request

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open ChartDictionaryGerms (sum_length)
open FinitePolePilotChain (diskCap)
open GaussianCoefficientNameBounds (unit)
open OrdinaryInvolutionLogEulerRows (modulus)
open PrimeRemainderLaplaceCoefficientBuffer (buffer_length)
open PrimeRemainderMellinDirichletPrefix (panels)
open RHContourChartPoles (pole)
open RHContourCorrectionPrefix (cap terms outer)
open RHContourInitialDiskFit (chart)
open RHContourInitialShares (tail from_tail)
open RHContourInitialSplit (agree corrected table)
open RHContourMellinWindow (weightBody)
open RHContourRealCentre (point direction centres point_at)
open RHContourRealIndex (indexed)
open RHContourRealShares (natural_factor)
open RationalGaussianEmbedding (axis)
open WeightedContourRH (chartOrigin)
open ZeroFreeModelChart (zero_free_chart_length)

variable {Γ : List (Fm PTm 1)} (r : Request) (W D c P t m I : PTm 1)

def correctionTable :=
  table (r.realGrid W D c P) (terms (r.longGrid (r.initialLength W D c P)) r.payload)
    (r.initialDegree W D c P) I (var 0)

def correctedProgram :=
  RHContourCorrectionPath.program r.K (pole r.w.J r.w.C r.w.E) r.w.f (chartOrigin r.w.J)
    (r.realRegular t m) (r.realTwisted t m) (direction W r.w.E D)
    (r.correctionTable W D c P I) (r.initialDegree W D c P) (centres r.w.J W r.w.E D)

theorem readDatum (a : PTm 1) : inst1 a (var 0 : PTm 1) = a :=
  (congrArg (Syn.subst · a) (funext fun i => by fin_cases i; rfl) :
    inst1 a (var 0 : PTm 1) = Syn.subst var a).trans (Syn.subst_id a)

theorem corrected_at_zero :
    let g := r.realGrid W D c P
    let h := r.longGrid (r.initialLength W D c P)
    let d := r.initialDegree W D c P
    let Z := inst3 (r.correctedProgram W D c P t m I) zero (r.initialDigits W D c P) (var 0)
    let G := chart r.K (pole r.w.J r.w.C r.w.E) r.w.f (chartOrigin r.w.J)
      (r.realRegular t m) (r.realTwisted t m) (point r.w.J W r.w.E D zero) (direction W r.w.E D) d
    Γ ⊢[PRAAx] length Z ≐ succ d ⋏
      corrected g (r.majorant h) (indexed (weightBody h) r.payload) I d (var 0) Z G := by
  intro g h d Z G
  have len : Γ ⊢[PRAAx] length G ≐ succ d := zero_free_chart_length _ _ _ _ _ _ _ _ _ _ _
  simp only [Z,correctedProgram,RHContourCorrectionPath.program,RHContourCorrectionProgram.read,
    RHContourRealModelGerms.program_at,point_at,readDatum]
  exact .andI (sum_length _ _ _) (RHContourCorrectionProgram.initial g (r.majorant h)
    (indexed (weightBody h) r.payload) G I d (var 0) len)

theorem correction_prefix (F U H j : PTm 1)
    (tests : Γ ⊢[PRAAx] r.initialTests W D c P t F m U H)
    (hK : Γ ⊢[PRAAx] axis r.K) (hκ : Γ ⊢[PRAAx] axis r.κ)
    (hj : Γ ⊢[PRAAx] le j (r.initialLevel W D c P)) :
    let h := r.longGrid (r.initialLength W D c P)
    let N := RHContourInitialPrime.count (r.realGrid W D c P) (r.initialLevel W D c P) (var 0)
    let Q := r.correctionTable W D c P I
    (Γ ⊢[PRAAx] le I (panels h (unit j) x)) →
    (Γ ⊢[PRAAx] tail h I N x r.p r.w.C r.w.E r.K r.κ r.w.f) →
    (Γ ⊢[PRAAx] le I N ⋏ agree (r.majorant h) (indexed (weightBody h) r.payload) I N (var 0) ⋏
      (length Q ≐ succ (r.initialDegree W D c P)) ⋏
      diskCap Q (r.duration W D+num 128) one (cap j U H) one) := by
  intro h N Q hI positive
  have bounds := outer (r.realGrid W D c P) h r.payload (var 0) x (r.initialLevel W D c P)
    (r.initialLength W D c P) (succ m) r.p W r.w.C r.w.E D r.K r.κ r.w.f U H I j
    (r.initialDegree W D c P) tests.andE₂.andE₂.andE₁ hK hκ
    (natural_factor (GeneratedExponentTables.count modulus)) hj hI
  exact .andI bounds.andE₁ (.andI (from_tail h I N x r.p r.w.C r.w.E r.K r.κ r.w.f
    r.payload (.eqRefl _) positive) (.andI (buffer_length _ _ _ _ _) bounds.andE₂))

#print axioms corrected_at_zero
#print axioms correction_prefix

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionQueryRule.Request
