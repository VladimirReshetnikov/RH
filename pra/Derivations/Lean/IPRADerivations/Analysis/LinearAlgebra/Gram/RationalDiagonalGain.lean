import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalJointGain
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalEmptyTail

/-! # Extra gain when the two isometries agree

There are no tail columns. A lower index z on each exceptional
pairing survives the two cuts and contributes directly to the gain.
The proof uses neither a tail pairing nor divisibility of that pairing. -/

set_option autoImplicit false
set_option maxHeartbeats 890000
set_option maxRecDepth 11000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.Side

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Gauges
open RationalDeterminantPrimeIntegral (integerMatrix)
open RationalGramFactors (disc)
open RationalIndependentColumns (zero_rank_of_equal)
open RationalMatrixAlgebra (matEq)
open RationalSupMetric (denominatorOf)
open RationalSymmetricFactorization (symmetric positivePivots)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {P H U V J O b j t e τ σ T M N f I D z : PTm n}
variable {K E F F' d : PTm n}

theorem diagonal_bound (x : Side n)
    (hb : Γ ⊢[PRAAx] le one b)
    (sp : Γ ⊢[PRAAx] symmetric P b) (pp : Γ ⊢[PRAAx] positivePivots P b)
    (sh : Γ ⊢[PRAAx] symmetric H b) (ph : Γ ⊢[PRAAx] positivePivots H b)
    (hm : Γ ⊢[PRAAx] le one M) (hn : Γ ⊢[PRAAx] le one N)
    (h : Γ ⊢[PRAAx] x.valid P H U V J O b j t e τ T M N f)
    (same : Γ ⊢[PRAAx] matEq U V b b)
    (meet : Γ ⊢[PRAAx] le z (x.minorValue H b e))
    (low : let X := x.lattice j t M
      Γ ⊢[PRAAx] le (D*denominatorOf (disc J X j x.cut.p)) (pw I two*magnitude (disc J X j x.cut.p))) :
    Γ ⊢[PRAAx] commonBound D (x.cut.gauge M N f) T z I τ := by
  have rank := h.andE₁.andE₂.andE₂.andE₁
  have empty := rank.eqSymm.eqTrans (zero_rank_of_equal sp pp same)
  have est := x.estimates_at hb sh ph hm hn h meet low
  exact empty_tail (x.cut.bounds sh ph est).andE₁ empty

theorem diagonal_gain (x y : Side n) (a w : Frame n)
    (hb : Γ ⊢[PRAAx] le one b)
    (sp : Γ ⊢[PRAAx] symmetric P b) (pp : Γ ⊢[PRAAx] positivePivots P b)
    (sh : Γ ⊢[PRAAx] symmetric H b) (ph : Γ ⊢[PRAAx] positivePivots H b)
    (hm : Γ ⊢[PRAAx] le one M) (hn : Γ ⊢[PRAAx] le one N)
    (ij : Γ ⊢[PRAAx] integerMatrix J j)
    (sj : Γ ⊢[PRAAx] symmetric J j) (pj : Γ ⊢[PRAAx] positivePivots J j)
    (forward : Γ ⊢[PRAAx] a.valid x y E F F' j t d M σ)
    (back : Γ ⊢[PRAAx] w.valid y x E F' F j t d M τ)
    (left : Γ ⊢[PRAAx] x.valid P H U V J O b j t e τ T M N f)
    (right : Γ ⊢[PRAAx] y.valid P H U V J O b j t e σ T M N f)
    (eq : Γ ⊢[PRAAx] x.compatible y H U V K b e)
    (same : Γ ⊢[PRAAx] matEq U V b b)
    (mx : Γ ⊢[PRAAx] le z (x.minorValue H b e))
    (my : Γ ⊢[PRAAx] le z (y.minorValue H b e)) :
    let D := x.value y J j t M
    Γ ⊢[PRAAx] le one D ⋏ gain D (x.cut.gauge M N f) (y.cut.gauge M N f) T z one := by
  have h := costs x y a w sp pp sh ph ij sj pj hm left right eq forward back
  have first : Γ ⊢[PRAAx] indexBound σ σ := .andI (le_refl _) (a.positive forward)
  have second : Γ ⊢[PRAAx] indexBound τ τ := .andI (le_refl _) (w.positive back)
  exact .andI h.andE₁ (common_gain first second
    (x.diagonal_bound hb sp pp sh ph hm hn left same mx h.andE₂.andE₁)
    (y.diagonal_bound hb sp pp sh ph hm hn right same my h.andE₂.andE₂))

#print axioms diagonal_gain

end LeanProofs.IPRA.Analysis.PairedDiscriminants.Side
