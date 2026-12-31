import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalEvenPointFrame
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryMovingClassCover
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryMovingReduction

/-! # A short frame for an arbitrary point of the moving ordinary order

The dual scale K satisfies 2K = Pd, where P is the cyclotomic conductor.
The twist residue gives d ≥ 12. Thus the construction works at every
positive rank U and fits the energy budget used by the class index. -/

set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 62000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryMovingTrace

open_ipra
open LeanProofs.IPRA.Analysis
open FinalLevelPlaceCount (fullCount)
open OrdinaryTraceOrder (binaryIndex ternaryIndex level_conductor)
open OrdinaryTwistParameter (coefficient_spec)
open PrimeRemainderAdmissibleConductor (conductor)
open Primes (prime)
open RationalArgmin (rationalLE)
open RationalCovering (frameScale)
open RationalDeterminantOrder (dualWitness)
open RationalDoubleCoset (isometricPoint regularGL localFrame point shortPointFrame
  short_point_even pointFrame_local)
open RationalIntegralBlocks (integerRect)
open RationalMetricGraph.TraceOrder (integral_dual_at)
open RationalProjectedEnergy (blockGram blockNorm)
open RationalQuadratic (certificate_valid)
open RationalSignedInteger (natCode)
open TerminalLiftKernel.Program (traceEnergy)

variable {n : ℕ} {Γ : List (Fm PTm n)} {L : PTm 2} {U D t p : PTm n}

theorem twice_scale (d X : PTm n) :
    Γ ⊢[PRAAx] two*(atLevel d X).scale ≐ conductor (num 18480) X*d := by
  let a := binaryIndex X
  let b := ternaryIndex X
  refine Prf.eqTrans ?_ (congrMul (level_conductor X) (.eqRefl d))
  change Γ ⊢[PRAAx] two*(pw (num 2) (succ a) * (num 3 * pw (num 3) b *
    (num 5 * one * (num 7 * one * (num 11 * one * d))))) ≐
      SpreadNeighborOrdinaryConductor.conductor (succ a) b*d
  unfold SpreadNeighborOrdinaryConductor.conductor SpreadNeighborOrdinaryConductor.odd
  ipra_rw [pw_succ (num 2) (succ a),pw_succ (num 3) b]
  ipra_ring

theorem scale_bounds (d X : PTm n) (res : Γ ⊢[PRAAx] rem d (num 18480) ≐ num 9239) :
    let K := (atLevel d X).scale
    Γ ⊢[PRAAx] le (num 5) K ⋏ le K (conductor (num 18480) X*d) := by
  intro K
  have eq := twice_scale (Γ := Γ) d X
  have hp : Γ ⊢[PRAAx] le one (conductor (num 18480) X) := by
    ipra_pos using [conductor, PrimeRemainderAdmissibleRanks.placePeriod]
  have low : Γ ⊢[PRAAx] le (two*num 5) (succ (num 11)) := by ipra_le 2
  have hd := le_trans low (coefficient_spec res).andE₂.andE₂.andE₂
  exact .andI (Common.mul_cancel_le Common.one_le_two
    (le_congr (one_mul _) eq.eqSymm (Common.mul_le_mul hp hd)))
    (le_congr (one_mul K) eq (mul_le_mul_right K Common.one_le_two))

theorem moving_dual_frame (d X : PTm n) (res : Γ ⊢[PRAAx] rem d (num 18480) ≐ num 9239) :
    let A := atLevel d X
    let h := two*fullCount (num 18480) X
    Γ ⊢[PRAAx] dualWitness (metric d X) A.frame h A.rows A.scale ⋏ integerRect A.frame A.rows h := by
  have v := certificate_valid (coefficient_spec res).andE₁
  exact integral_dual_at (atLevel d X) (OrdinaryTraceExtension.tables_valid _ _ v)
    (moving_frame d X) (dimension d X)

def movingPointFrame (L : PTm 2) (d X U D t : PTm n) :=
  let A := atLevel d X
  shortPointFrame L A.E A.C U (two*fullCount (num 18480) X) D t A.scale

theorem moving_short_point (d X : PTm n) (res : Γ ⊢[PRAAx] rem d (num 18480) ≐ num 9239)
    (hu : Γ ⊢[PRAAx] le one U)
    (f : Γ ⊢[PRAAx] isometricPoint L (atLevel d X).E (atLevel d X).a (metric d X)
      U (two*fullCount (num 18480) X) D t) :
    let A := atLevel d X
    let h := two*fullCount (num 18480) X
    let Y := movingPointFrame L d X U D t
    Γ ⊢[PRAAx] regularGL A.E A.a U h Y ⋏
      rationalLE (blockNorm (metric d X) Y U h) (natCode (U*traceEnergy (conductor (num 18480) X) d U)) ⋏
      integerRect (blockGram (metric d X) Y U h) (U*h) (U*h) := by
  have size := scale_bounds d X res
  have dual := moving_dual_frame d X res
  exact short_point_even (fullCount (num 18480) X) hu size.andE₁ size.andE₂
    (trace_basis_at_level d X res) f dual.andE₁ dual.andE₂

theorem moving_short_local (d X : PTm n) (res : Γ ⊢[PRAAx] rem d (num 18480) ≐ num 9239)
    (hp : Γ ⊢[PRAAx] prime p)
    (f : Γ ⊢[PRAAx] isometricPoint L (atLevel d X).E (atLevel d X).a (metric d X)
      U (two*fullCount (num 18480) X) D t) :
    let A := atLevel d X
    let h := two*fullCount (num 18480) X
    Γ ⊢[PRAAx] localFrame A.E A.a (metric d X) p (point L p D (U*h) t)
      (movingPointFrame L d X U D t) U h := by
  have dual := moving_dual_frame d X res
  exact pointFrame_local (frameScale (U*(two*fullCount (num 18480) X)) U (atLevel d X).scale)
    hp (trace_basis_at_level d X res) f dual.andE₁ dual.andE₂

theorem moving_short_closed (L : PTm 2) (d X U D t p : PTm n) :
    let A := atLevel d X
    let h := two*fullCount (num 18480) X
    let H := metric d X
    let Y := movingPointFrame L d X U D t
    let R := U*traceEnergy (conductor (num 18480) X) d U
    ([] : List (Fm PTm 0)) ⊢[PRAAx] univ n
      (rem d (num 18480) ≐ num 9239 ⟶ le one U ⟶ isometricPoint L A.E A.a H U h D t ⟶
        (regularGL A.E A.a U h Y ⋏ rationalLE (blockNorm H Y U h) (natCode R) ⋏
          integerRect (blockGram H Y U h) (U*h) (U*h)) ⋏
        (prime p ⟶ localFrame A.E A.a H p (point L p D (U*h) t) Y U h)) := by
  intro A h H Y R
  refine closeUniv n ?_
  ipra_enter [res,hu,f]
  exact .andI (moving_short_point d X res hu f)
    (.impI (moving_short_local d X res.wk .hyp0 f.wk))

#print axioms twice_scale
#print axioms scale_bounds
#print axioms moving_dual_frame
#print axioms moving_short_point
#print axioms moving_short_local
#print axioms moving_short_closed

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryMovingTrace
