import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateAccountInstall

/-! A sample with the four upper estimates, correction terms, precision and denominator already accounted for. Only existence in the generated model will be used. -/

set_option autoImplicit false
set_option maxHeartbeats 1530000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateAccount

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalModelGuard (theory maximal)
open TerminalModelNumerals (Generated)
open TerminalLatticeSample (OrbitSample Readings localCheck fieldInput liveEntries)
open TerminalGainCofinalSource (data)
open TerminalRateClearing (denominator)
open TerminalRateSchedule (window)
open NearRowsCofinal (cutoffCoordinate)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open TerminalLatticeSample (allowance rateReading source_of_field)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open TerminalContext (Uses close)
open TerminalRateClearing (exact_scale)
open TerminalLatticeSample (Calibrated identifies)

variable {Γ : List (Fm PTm 1)}

variable {s : Inputs} {t : PTm 1} {M : PRAModel} {x : M.V}

structure Sample (s : Inputs) (t : PTm 1) (Ω : Set (Fm PTm 1)) where
  p : OrbitSample s t
  C : PTm 1
  X : PTm 1
  word : PTm 1
  prime : PTm 1
  h : PTm 1
  k : PTm 1
  I : PTm 1
  bounded : window (data s cutoffCoordinate t p.M prime) ∈ Ω
  ratio : le h (two*k) ∈ Ω
  conjugation : identifies p C Ω
  minor : (ready p C X).tracks word X ∈ Ω
  tests : Tests s t Ω (ready p C X) prime h k
  balance : tests.affordable I ∈ Ω

theorem calibrate (gen : Generated M x) (a : Sample s t (theory M x))
    (left : s.leftModulus = num 18480) (right : s.rightModulus = one)
    (f : source s.leftModulus s.twist ∈ theory M x) (d : source s.rightModulus s.twist ∈ theory M x)
    (large : le (cutoffWithPlaces s t) cutoffCoordinate ∈ theory M x) :
    Nonempty (Calibrated s t (theory M x)) := by
  obtain ⟨tests⟩ := a.tests.readings gen a.p a.C a.X a.I left right f d large a.bounded a.balance
  exact ⟨⟨install a.p a.C,a.C,a.X,a.word,a.p.M,a.prime,a.h,a.k,
    a.tests.hM,And.left a.bounded,a.ratio,a.conjugation,a.minor,tests⟩⟩

#print axioms calibrate

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateAccount
