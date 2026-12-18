import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadClassRealEnergy
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadClassRationalCorrelation
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.SpreadSingularCodeCharacter
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselCharacter
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselRationalRead

/-! # One-level Bessel bounds for the simultaneous character test

On the active fiber the trace must be the model dimension times
the real part of the one-level character. Both the sampled phase
and the normalized rational reference have the required energy. -/

set_option autoImplicit false
set_option maxHeartbeats 340000
set_option maxRecDepth 26000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel

open_ipra exports
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open Simultaneous
  (factorModulus factor)
open GaussianPositiveRealArithmetic (positive positive_congr)
open GaussianRationalMetric (qsub)
open GaussianRationalNaturalScale (naturalPoint)
open GaussianRationalSyntheticBounds (natCode subst_natCode)
open GaussianRationalSyntheticDivision (qsub_congr)
open RationalAlgebra (multiply_congr)
open RationalArithmetic (multiply)
open RationalGaussianRealPart (realBody)
open RationalProjectedEnergy (ProjectionData)
open RationalSumLinearity (scaledBody scaled_term)
open SpreadClassPairing (character meanEnergy real_energy)
open SpreadDualVolume (dimension)
open SpreadSingular (field survivors nonempty factor_field tracesOn character_by_factor)

variable {n : ℕ} {Γ : List (Fm PTm n)} {side : Bool}
    {q p d r k f s y : PTm n} {Y U : PTm 2}

def scaledReal (Y : PTm 2) := scaledBody (realBody Y)
def realData (s y : PTm n) := pairT (natCode s) y
ipra_subst realData [subst_natCode]

theorem scaled_real_at (Y : PTm 2) (s y i : PTm n) :
    Γ ⊢[PRAAx] inst2 (scaledReal Y) i (realData s y) ≐
      multiply (natCode s) (fstT (inst2 Y i y)) := by
  simpa only [scaledReal,realData,RationalFiniteSum.term,realBody,inst2,subst_fstT]
    using scaled_term (Γ := Γ) (realBody Y) i (natCode s) y

theorem sample_trace_at (U : PTm 2) (p r k f s a z i : PTm n) (hs : Γ ⊢[PRAAx] le one s) :
    let x := datum p r k f s a z
    Γ ⊢[PRAAx] inst2 (scaledReal (character (action U))) i (realData s (pairT s x)) ≐
      multiply (natCode s) (fstT (value p r k f s x i)) :=
  (scaled_real_at (character (action U)) s (pairT s (datum p r k f s a z)) i).eqTrans
    (multiply_congr (.eqRefl _) (congrFst (character_read U p r k f s a z i hs)))

theorem reference_trace_at (p r k f s z i : PTm n) :
    Γ ⊢[PRAAx] inst2 (scaledReal normalizedPhase) i (realData s (Dilation.key p r k f z)) ≐
      multiply (natCode s) (fstT (rationalAt p r k f i)) :=
  (scaled_real_at normalizedPhase s (Dilation.key p r k f z) i).eqTrans
    (multiply_congr (.eqRefl _) (congrFst (rational_at p r k f z i)))

theorem character_of_energy (D : ProjectionData n)
    (hq : Γ ⊢[PRAAx] field q d) (hp : Γ ⊢[PRAAx] field p d)
    (read : Γ ⊢[PRAAx] tracesOn side D.model (scaledReal Y) q p d f s D.modelArg (realData s y))
    (energy : let m := factorModulus side q p
      let G := survivors m d f
      Γ ⊢[PRAAx] positive (qsub (naturalPoint two) (meanEnergy Y conjugate G G (parameters m d f) y))) :
    let N := Simultaneous.total q p d f
    let u := Simultaneous.args q p d f
    Γ ⊢[PRAAx] (D.onFiber (factor (!side)) u zero s).characterTest s N u := by
  have h := factor_field side hq hp
  let m := factorModulus side q p
  let G := survivors m d f
  have real := real_energy Y conjugate G G (parameters m d f) y two (nonempty m d f h) energy
  have cap := scaled_correlation (realBody Y) m d f y two s h real
  exact character_by_factor (side := side) (f := f) (s := s) (H := scaledReal Y)
    (y := realData s y) D y hq hp read cap

theorem sampled_character_test (D : ProjectionData n) (a z : PTm n)
    (hq : Γ ⊢[PRAAx] field q (dimension r k)) (hp : Γ ⊢[PRAAx] field p (dimension r k))
    (hs : Γ ⊢[PRAAx] le one s) (hf : Γ ⊢[PRAAx] le (two*f) (pred (factorModulus side q p)))
    (read : let m := factorModulus side q p
      let x := datum m r k f s a z
      Γ ⊢[PRAAx] tracesOn side D.model (scaledReal (character (action U))) q p (dimension r k) f s
        D.modelArg (realData s (pairT s x))) :
    let N := Simultaneous.total q p (dimension r k) f
    let u := Simultaneous.args q p (dimension r k) f
    Γ ⊢[PRAAx] (D.onFiber (factor (!side)) u zero s).characterTest s N u := by
  let m := factorModulus side q p
  have h := factor_field side hq hp
  refine character_of_energy (side := side) (f := f) (s := s) (Y := character (action U))
    (y := pairT s (datum m r k f s a z)) D hq hp read ?_
  have e := energy_level (Γ := Γ) (character (action U)) m (dimension r k) f
    (survivors m (dimension r k) f) zero s (packet r k s a z)
  exact positive_congr (qsub_congr (.eqRefl _) e)
    (mass U m r k f s a z zero h.andE₂.andE₂ hf hs)

theorem reference_character_test (D : ProjectionData n) (z : PTm n)
    (hq : Γ ⊢[PRAAx] field q (dimension r k)) (hp : Γ ⊢[PRAAx] field p (dimension r k))
    (hf : Γ ⊢[PRAAx] le (two*f) (pred (factorModulus side q p)))
    (read : let m := factorModulus side q p
      Γ ⊢[PRAAx] tracesOn side D.model (scaledReal normalizedPhase) q p (dimension r k) f s
        D.modelArg (realData s (Dilation.key m r k f z))) :
    let N := Simultaneous.total q p (dimension r k) f
    let u := Simultaneous.args q p (dimension r k) f
    Γ ⊢[PRAAx] (D.onFiber (factor (!side)) u zero s).characterTest s N u :=
  character_of_energy (side := side) (f := f) (s := s) (Y := normalizedPhase)
    (y := Dilation.key (factorModulus side q p) r k f z) D hq hp read
    (normalized_mass (factorModulus side q p) r k f z (factor_field side hq hp).andE₂.andE₂ hf)

#print axioms sample_trace_at
#print axioms reference_trace_at
#print axioms sampled_character_test
#print axioms reference_character_test

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel
