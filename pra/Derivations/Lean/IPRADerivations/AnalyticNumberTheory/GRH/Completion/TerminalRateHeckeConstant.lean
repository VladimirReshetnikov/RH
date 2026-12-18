import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateHeckePaired
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateHeckeScalars
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeEvaluationRatios

/-! # The fixed two-prime multiplier on the Hecke schedule

Use the same multiplier for the ordinary ratios and the auxiliary
square, allowing different numbers of slots. The constant family
charges no finite fees and its real price fits the far cutoff.
-/

set_option autoImplicit false
set_option maxHeartbeats 570000
set_option maxRecDepth 14500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateHeckeBudget

open_ipra
open LeanProofs.IPRA.Analysis
open Products (fact)
open RationalLogarithmRate (scalarFactors)
open RationalPrimeValuation (integralFactors)
open RationalProductValues (pairedOrder paired_positive)
open SignedPrimeHeight (ChainRatios constantFamily constant_each)
open PrimeRemainderAdmissibleRanks (auxiliaryRank)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderCofinalPrincipalLevel (cofinalBase farCutoff)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open TerminalGainCofinalSource (data)
open TerminalLocalHeight (Chart)
open TerminalRateClearing (denominator)

variable {Γ : List (Fm PTm 1)}

theorem paired_inputs (s : Inputs) (x t B P E M L n q p : PTm 1) (z : Chart) (d : ChainRatios)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x)
    (hB : Γ ⊢[PRAAx] le one B)
    (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (qwin : Γ ⊢[PRAAx] le q (pw (cofinalBase s x t) (num 11)))
    (pwin : Γ ⊢[PRAAx] le p (pw (cofinalBase s x t) (num 11)))
    (count : Γ ⊢[PRAAx] le n (pairs (data s x t B P).lifts (auxiliaryRank x))) :
    let o := data s x t B P
    let K := denominator s x t B
    let V := scale o z K E M L
    let T := fact o.far*E*fact L
    let W := d.fixed (pairedOrder q p (num 4))
    let A := constantFamily K o.far
    Γ ⊢[PRAAx] ramified V A n o.lifts (auxiliaryRank x) o.far T ⋏
      scalarFactors W.h A.arch n W.u K (var 0) ⋏ integralFactors W.h n W.u (z.extent o) := by
  intro o K V T W A
  have hd := (TerminalRateClearing.exact_scale s x t B srcF srcG large hB).andE₁
  have size : Γ ⊢[PRAAx] le (pairedOrder q p (num 4)) (pw two o.far) :=
    le_trans (paired_fits s x t q p srcF srcG large qwin pwin)
      (pw_le_pw_exp Common.one_le_two (Common.monus_le_self (farCutoff s x t) two))
  exact .andI (.andI count (constant_each V o.far n)) (.andI
    (d.fixed_real n hd (paired_positive _ hq hp) size)
    (d.fixed_tail _ n (z.extent o)))

#print axioms paired_inputs

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateHeckeBudget
