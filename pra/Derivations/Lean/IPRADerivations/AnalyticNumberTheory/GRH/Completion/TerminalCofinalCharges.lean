import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Products.TerminalGainCofinalSource
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalSourceGain
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexBinary
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadWeightLogNear
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalMaximalContext

/-! The charges on the source data hold for the actual cofinal source.
They follow from the public guards, a positive logarithm scale, an
exception bound above the far cutoff and the ratio of the two heights.
In a maximal consistent extension they are therefore members as soon
as those six statements are.

`conjunction` repeats the formula of `TerminalLatticeSample.charges`
(module `TerminalLatticeSampleJoint`), which is far from this module's
imports. The two were compared by reading and not by compilation. -/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalCofinalCharges

open_ipra
open LeanProofs.IPRA.Analysis
open GammaEulerMesh (factorial_positive)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open QuarticTaylorBudgets (strictBinaryLength)
open SpreadWeightLogNear (far_cutoff_guards)
open TerminalContext (Uses Consistent close)
open TerminalGainCofinalSource (data)
open TerminalJoinNearBound (farCutoff)
open TerminalOriginalPrimeExponent (SourceData)

variable {Γ : List (Fm PTm 1)}

/-- The five charges on source data: the binary length of the base against its logarithm, the
ratio of the two heights, the exception bound, positive lifts and a positive scale. -/
def conjunction (o : SourceData) (h k : PTm 1) : Fm PTm 1 :=
  le (strictBinaryLength o.base*o.baseLogDen) (num 3*o.baseLogNum) ⋏
  le h (two*k) ⋏ le o.far o.exceptionPrime ⋏ le one o.lifts ⋏ le one (TerminalSourceGain.scale o)

/-- The far cutoff of the cofinal source is the far cutoff of the terminal comparison. -/
theorem far_eq (s : Inputs) (x t B P : PTm 1) : (data s x t B P).far = farCutoff s x t := rfl

theorem of_guards (s : Inputs) (x t B P h k : PTm 1)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x)
    (hB : Γ ⊢[PRAAx] le one B)
    (hP : Γ ⊢[PRAAx] le (farCutoff s x t) P)
    (hk : Γ ⊢[PRAAx] le h (two*k)) :
    Γ ⊢[PRAAx] conjunction (data s x t B P) h k := by
  ipra_rcases far_cutoff_guards s x t srcF srcG large as ⟨hN,hQ,hQN⟩
  have digits := TerminalIndexBinary.length (Γ := Γ) B _ _ hB hQ hN hQN
  have lifts : Γ ⊢[PRAAx] le one (data s x t B P).lifts := pw_one_le Common.one_le_two _
  have scale : Γ ⊢[PRAAx] le one (TerminalSourceGain.scale (data s x t B P)) :=
    Common.one_le_mul _ _ (Common.one_le_mul _ _ Common.one_le_two (factorial_positive _))
      (Common.one_le_mul _ _ (factorial_positive _) (factorial_positive _))
  exact .andI digits (.andI hk (.andI hP (.andI lifts scale)))

/-- With the logarithm scale one, the exception bound at the far cutoff and equal heights, the
charges follow from the public guards alone. -/
theorem at_far (s : Inputs) (x t h : PTm 1)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x) :
    Γ ⊢[PRAAx] conjunction (data s x t one (farCutoff s x t)) h h :=
  of_guards s x t one (farCutoff s x t) h h srcF srcG large (le_refl _) (le_refl _)
    (by ipra_le!)

/-- In a maximal consistent extension the charges are members when the six statements are. -/
theorem member {Ω : Set (Fm PTm 1)} (max : Maximal Consistent Ω) (s : Inputs) (x t B P h k : PTm 1)
    (srcF : source s.leftModulus s.twist ∈ Ω)
    (srcG : source s.rightModulus s.twist ∈ Ω)
    (large : le (cutoffWithPlaces s t) x ∈ Ω)
    (hB : le one B ∈ Ω)
    (hP : le (farCutoff s x t) P ∈ Ω)
    (hk : le h (two*k) ∈ Ω) :
    conjunction (data s x t B P) h k ∈ Ω := by
  let Δ : List (Fm PTm 1) := [source s.leftModulus s.twist, source s.rightModulus s.twist,
    le (cutoffWithPlaces s t) x, le one B, le (farCutoff s x t) P, le h (two*k)]
  have use : Uses Ω Δ := by
    intro a ha
    simp only [Δ, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  exact close max use (of_guards s x t B P h k (.hyp (by simp [Δ])) (.hyp (by simp [Δ]))
    (.hyp (by simp [Δ])) (.hyp (by simp [Δ])) (.hyp (by simp [Δ])) (.hyp (by simp [Δ])))

/-- The same with the choices of `at_far`: the three public guards suffice. -/
theorem member_at_far {Ω : Set (Fm PTm 1)} (max : Maximal Consistent Ω) (s : Inputs) (x t h : PTm 1)
    (srcF : source s.leftModulus s.twist ∈ Ω)
    (srcG : source s.rightModulus s.twist ∈ Ω)
    (large : le (cutoffWithPlaces s t) x ∈ Ω) :
    conjunction (data s x t one (farCutoff s x t)) h h ∈ Ω := by
  let Δ : List (Fm PTm 1) := [source s.leftModulus s.twist, source s.rightModulus s.twist,
    le (cutoffWithPlaces s t) x]
  have use : Uses Ω Δ := by
    intro a ha
    simp only [Δ, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl <;> assumption
  exact close max use (at_far s x t h (.hyp (by simp [Δ])) (.hyp (by simp [Δ])) (.hyp (by simp [Δ])))

#print axioms of_guards
#print axioms member
#print axioms member_at_far

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalCofinalCharges
