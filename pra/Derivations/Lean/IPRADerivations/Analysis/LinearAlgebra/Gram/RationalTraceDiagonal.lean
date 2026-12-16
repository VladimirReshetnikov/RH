import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTracePairInput
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceFullSplit
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFullCut
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTestSurjection

/-! # The diagonal estimate with the unscaled test determinant

A positive term makes the test forms surjective. When the two maps
agree this forces full exceptional width and leaves no tail columns. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 12500

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.TracePair

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Gauges (gain)
open RationalDeterminantPrimeIntegral (integerMatrix)
open RationalIndependentColumns (zero_rank_of_equal)
open RationalMatrixAlgebra (matEq)
open RationalSelectedTests (right_inverse)
open RationalSymmetricFactorization (symmetric positivePivots)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {P H U V N f c d τ M p D' D I T J O j t z : PTm n}

theorem tested_diagonal (s : TracePair n) (x : Side n)
    (hf : Γ ⊢[PRAAx] le one f) (hc : Γ ⊢[PRAAx] le one c)
    (price : Γ ⊢[PRAAx] s.priced x H (two*f) N c d) :
    let h := two*f
    let b := s.v*h
    let e := two*h
    let X := s.tested x h
    (Γ ⊢[PRAAx] le one b) → (Γ ⊢[PRAAx] symmetric H b) → (Γ ⊢[PRAAx] positivePivots H b) →
    (Γ ⊢[PRAAx] symmetric P b) → (Γ ⊢[PRAAx] positivePivots P b) →
    (Γ ⊢[PRAAx] X.valid P H U V J O b j t e τ T M N f) →
    (Γ ⊢[PRAAx] x.cut.checked P H U V b x.tail D' I τ T M N f) →
    (Γ ⊢[PRAAx] matEq U V b b) → (Γ ⊢[PRAAx] le z (X.minorValue H b e)) →
    (Γ ⊢[PRAAx] x.cut.p ≐ h*p) → (Γ ⊢[PRAAx] D' ≐ D*pw (s.discriminant h) p) →
    (Γ ⊢[PRAAx] commonBound D (x.cut.traceGauge M N f c d) T z I τ) := by
  intro h b e X hb sh ph sp pp valid checked same low psize power
  unfold priced at price
  dsimp only at price
  ipra_rcases price as ⟨reg,sz,hd,_,_,cap⟩
  have hh := Common.one_le_mul _ _ Common.one_le_two hf
  have section' := right_inverse hc (s.exact_tests hh reg sz).andE₂
  have prep := valid.andE₁
  have cert := valid.andE₂.andE₁
  have full := x.cut.full_width sp pp prep cert same section'
  have empty := checked.andE₂.andE₁.eqSymm.eqTrans (zero_rank_of_equal sp pp same)
  exact s.full_split x.cut hf hd reg sz hb sh ph prep.andE₂.andE₂.andE₂.andE₂.andE₁
    full cert low psize prep.andE₁ empty checked.andE₂.andE₂.andE₂ power cap

variable {c' d' σ E F F' a K : PTm n}

theorem diagonal_gauges (s : TracePair n) (x y : Side n) (Y : PTm n) (v w : Side.Frame n)
    (hf : Γ ⊢[PRAAx] le one f) (hm : Γ ⊢[PRAAx] le one M) (hn : Γ ⊢[PRAAx] le one N)
    (hc : Γ ⊢[PRAAx] le one c) (hc' : Γ ⊢[PRAAx] le one c')
    (price : Γ ⊢[PRAAx] s.priced x H (two*f) N c d)
    (price' : Γ ⊢[PRAAx] (s.replaceTests Y).priced y H (two*f) N c' d')
    (ij : Γ ⊢[PRAAx] integerMatrix J j)
    (sj : Γ ⊢[PRAAx] symmetric J j) (pj : Γ ⊢[PRAAx] positivePivots J j) :
    let h := two*f
    let b := s.v*h
    let e := two*h
    let X := s.tested x h
    let X' := (s.replaceTests Y).tested y h
    (Γ ⊢[PRAAx] le one b) →
    (Γ ⊢[PRAAx] symmetric P b) → (Γ ⊢[PRAAx] positivePivots P b) →
    (Γ ⊢[PRAAx] symmetric H b) → (Γ ⊢[PRAAx] positivePivots H b) →
    (Γ ⊢[PRAAx] v.valid X X' E F F' j t a M σ) →
    (Γ ⊢[PRAAx] w.valid X' X E F' F j t a M τ) →
    (Γ ⊢[PRAAx] X.valid P H U V J O b j t e τ T M N f) →
    (Γ ⊢[PRAAx] X'.valid P H U V J O b j t e σ T M N f) →
    (Γ ⊢[PRAAx] X.compatible X' H U V K b e) →
    (Γ ⊢[PRAAx] matEq U V b b) →
    (Γ ⊢[PRAAx] le z (X.minorValue H b e)) → (Γ ⊢[PRAAx] le z (X'.minorValue H b e)) →
    (Γ ⊢[PRAAx] x.cut.p ≐ h*p) → (Γ ⊢[PRAAx] y.cut.p ≐ h*p) →
    (Γ ⊢[PRAAx] x.value y J j t M ≐ D*pw (s.discriminant h) p) →
    (Γ ⊢[PRAAx] gain D (x.cut.traceGauge M N f c d) (y.cut.traceGauge M N f c' d') T z one) := by
  intro h b e X X' hb sp pp sh ph forward back left right eq same mx my px py power
  have joint := X.joint X' v w hb sp pp sh ph ij sj pj hm hn left right eq forward back
  have first : Γ ⊢[PRAAx] indexBound σ σ := .andI (le_refl _) (v.positive forward)
  have second : Γ ⊢[PRAAx] indexBound τ τ := .andI (le_refl _) (w.positive back)
  exact common_gain first second
    (s.tested_diagonal x hf hc price hb sh ph sp pp left joint.andE₂.andE₁ same mx px power)
    ((s.replaceTests Y).tested_diagonal y hf hc' price' hb sh ph sp pp right
      joint.andE₂.andE₂ same my py power)

#print axioms tested_diagonal
#print axioms diagonal_gauges

end LeanProofs.IPRA.Analysis.PairedDiscriminants.TracePair
