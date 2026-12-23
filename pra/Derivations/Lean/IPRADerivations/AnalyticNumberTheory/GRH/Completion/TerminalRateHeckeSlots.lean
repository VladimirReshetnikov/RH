import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateHeckePaired
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateHeckeScalars
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeAlgebraicSlots

/-! # Algebraic slots on the Hecke schedule

Reserve two units of the far cutoff for the finite fees. The
remaining binary exponent suffices for the common multiplier. -/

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
open SignedPrimeHeight (ChainRatios dyadicFamily dyadic_each)
open PrimeRemainderAdmissibleRanks (auxiliaryRank)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderCofinalPrincipalLevel (cofinalBase farCutoff cofinal_cutoff_bounds)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open TerminalGainCofinalSource (data)
open TerminalLocalHeight (Chart)
open TerminalRateClearing (denominator)

variable {Γ : List (Fm PTm 1)}

def algebraicFamily (s : Inputs) (x t B : PTm 1) (z : Chart) :=
  dyadicFamily (denominator s x t B) (monus (farCutoff s x t) two) z.clearing

/-- The integer multiplier is integral at all primes, so the support
can be fixed by a separate determinant calculation. -/
theorem slot_inputs_at (s : Inputs) (x t B P E M L n q p N : PTm 1) (z : Chart) (d : ChainRatios)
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
    let V := { scale o z K E M L with N := N }
    let T := fact o.far*E*fact L
    let W := d.fixed (pairedOrder q p (num 4))
    let A := algebraicFamily s x t B z
    Γ ⊢[PRAAx] ramified V A n o.lifts (auxiliaryRank x) o.far T ⋏
      scalarFactors W.h A.arch n W.u K (var 0) ⋏ integralFactors W.h n W.u N := by
  intro o K V T W A
  have hd := (TerminalRateClearing.exact_scale s x t B srcF srcG large hB).andE₁
  have cut := cofinal_cutoff_bounds s x t srcF srcG large
  have far : Γ ⊢[PRAAx] le two o.far :=
    le_trans (le_base_pw (pw_one_le (le_trans (Common.one_le_succ _) cut.andE₁) two))
      cut.andE₂.andE₂.andE₂.andE₁
  have room : Γ ⊢[PRAAx] le (monus o.far two+two) o.far :=
    le_congr (add_comm _ _) (eq_add_of_le far).eqSymm (le_refl _)
  have size := paired_fits s x t q p srcF srcG large qwin pwin
  have rows := dyadic_each (s := V) (M := M) (L := L) n rfl rfl room
  exact .andI (.andI count rows) (.andI (d.fixed_real n hd (paired_positive _ hq hp) size)
    (d.fixed_tail _ n N))

theorem slot_inputs (s : Inputs) (x t B P E M L n q p : PTm 1) (z : Chart) (d : ChainRatios)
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
    let A := algebraicFamily s x t B z
    Γ ⊢[PRAAx] ramified V A n o.lifts (auxiliaryRank x) o.far T ⋏
      scalarFactors W.h A.arch n W.u K (var 0) ⋏ integralFactors W.h n W.u (z.extent o) :=
  slot_inputs_at s x t B P E M L n q p (z.extent (data s x t B P)) z d
    srcF srcG large hB hq hp qwin pwin count

#print axioms slot_inputs_at
#print axioms slot_inputs

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateHeckeBudget
