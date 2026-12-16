import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalCheckedGain
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalJointCuts

/-! # Pair gain using the computed lattice discriminant -/

set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 9800

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.Side

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Gauges
open RationalDeterminantPrimeIntegral (integerMatrix)
open RationalIndependentColumns (nullity)
open RationalLocalQuotient (quotient)
open RationalMatrixAlgebra (matEq)
open RationalMatrixTraceAndProjectors (matSub metricGram)
open RationalSymmetricFactorization (symmetric positivePivots)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {P H U V J O j t e τ σ T M N f : PTm n}
variable {K E F F' d k i : PTm n}

theorem Frame.positive (z : Frame n) {x y : Side n} {I : PTm n}
    (h : Γ ⊢[PRAAx] z.valid x y E F F' j t d M I) :
    Γ ⊢[PRAAx] le one I := by
  unfold Frame.valid RationalCommonIndex.transition at h
  dsimp only at h
  ipra_rcases h as ⟨_,_,_,_,_,_,_,_,ib,_,_,_,_,cap⟩
  exact le_trans (RationalFrameIndex.spec ib).andE₂.andE₁ cap

theorem pair_gain (x y : Side n) (z w : Frame n)
    (hf : Γ ⊢[PRAAx] le one f) (hk : Γ ⊢[PRAAx] le one k)
    (hm : Γ ⊢[PRAAx] le one M) (hn : Γ ⊢[PRAAx] le one N)
    (ij : Γ ⊢[PRAAx] integerMatrix J j)
    (sj : Γ ⊢[PRAAx] symmetric J j) (pj : Γ ⊢[PRAAx] positivePivots J j)
    (forward : Γ ⊢[PRAAx] z.valid x y E F F' j t d M σ)
    (back : Γ ⊢[PRAAx] w.valid y x E F' F j t d M τ) :
    let b := two*f*k
    let u := monus k i*f
    let m := two*u
    let D := x.value y J j t M
    (Γ ⊢[PRAAx] symmetric P b) → (Γ ⊢[PRAAx] positivePivots P b) →
    (Γ ⊢[PRAAx] symmetric H b) → (Γ ⊢[PRAAx] positivePivots H b) →
    (Γ ⊢[PRAAx] matEq (metricGram P U b b) H b b) →
    (Γ ⊢[PRAAx] matEq (metricGram P V b b) H b b) →
    (Γ ⊢[PRAAx] nullity P (matSub U V b b) b b ≐ two*f*i) →
    (Γ ⊢[PRAAx] x.valid P H U V J O b j t e τ T M N f) →
    (Γ ⊢[PRAAx] y.valid P H U V J O b j t e σ T M N f) →
    (Γ ⊢[PRAAx] x.compatible y H U V K b e) →
    (Γ ⊢[PRAAx] integerMatrix (quotient M (pairingDifference P H U V x.cut.last y.cut.last b m) m) m) →
    (Γ ⊢[PRAAx] le one D ⋏ gain D (x.cut.gauge M N f) (y.cut.gauge M N f)
      T (pw M u) (pw two u)) := by
  intro b u m D sp pp sh ph hu hv ker left right eq localData
  have hb := Common.one_le_mul _ _ (Common.one_le_mul _ _ Common.one_le_two hf) hk
  have h := joint x y z w hb sp pp sh ph ij sj pj hm hn left right eq forward back
  have first : Γ ⊢[PRAAx] indexBound σ σ := .andI (le_refl _) (z.positive forward)
  have second : Γ ⊢[PRAAx] indexBound τ τ := .andI (le_refl _) (w.positive back)
  exact .andI h.andE₁ (checked_gain x.cut y.cut hf hk hm first second sp pp sh ph hu hv ker
    h.andE₂.andE₁ h.andE₂.andE₂ localData)

#print axioms pair_gain

end LeanProofs.IPRA.Analysis.PairedDiscriminants.Side
