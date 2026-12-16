import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceDiagonal
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTracePairJoint

/-! # The diagonal gain on the normalized joint lattice

The equal maps give an empty complement. Both test families
retain the full lower bound on the selected minor. The joint value
uses the top coefficient pairing on the original columns. -/

set_option autoImplicit false
set_option maxHeartbeats 1950000
set_option maxRecDepth 15500

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.TracePair

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Gauges (gain)
open RationalBlockAlgebraDeterminant (isBlockAlgMat)
open RationalDeterminantPrimeIntegral (integerMatrix)
open RationalIntegralBlocks (integerBasis integer_basis_trace)
open RationalMatrixAlgebra (matEq)
open RationalMetricGraph (topForm powerBasis integer_traceForm)
open RationalStarAlgebraTraceForm (traceForm)
open RationalSymmetricFactorization (symmetric positivePivots)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {H U V N f c d c' d' τ σ M T O t E F F' K J₀ l : PTm n}
variable {P z a : PTm n}

theorem diagonal_gain (s : TracePair n) (x y : Side n) (Y : PTm n) (v w : Side.Frame n)
    (hf : Γ ⊢[PRAAx] le one f) (hm : Γ ⊢[PRAAx] le one M) (hn : Γ ⊢[PRAAx] le one N)
    (hc : Γ ⊢[PRAAx] le one c) (hc' : Γ ⊢[PRAAx] le one c')
    (price : Γ ⊢[PRAAx] s.priced x H (two*f) N c d)
    (price' : Γ ⊢[PRAAx] (s.replaceTests Y).priced y H (two*f) N c' d') :
    let h := two*f
    let b := s.v*h
    let e := two*h
    let j := l*h
    let J := traceForm (s.trace h) J₀ l h
    let D := x.value y (traceForm (topForm s.E s.C h) J₀ l h) j t M
    let X := s.tested x h
    let X' := (s.replaceTests Y).tested y h
    (Γ ⊢[PRAAx] integerMatrix s.C h) → (Γ ⊢[PRAAx] integerBasis s.E h) →
    (Γ ⊢[PRAAx] powerBasis s.E h) →
    (Γ ⊢[PRAAx] isBlockAlgMat s.E s.a l l h J₀) → (Γ ⊢[PRAAx] integerMatrix J₀ j) →
    (Γ ⊢[PRAAx] isBlockAlgMat s.E s.a s.v s.v h U) →
    (Γ ⊢[PRAAx] isBlockAlgMat s.E s.a s.v s.v h V) →
    (Γ ⊢[PRAAx] isBlockAlgMat s.E s.a l s.v h O) →
    (Γ ⊢[PRAAx] le one b) →
    (Γ ⊢[PRAAx] symmetric P b) → (Γ ⊢[PRAAx] positivePivots P b) →
    (Γ ⊢[PRAAx] symmetric H b) → (Γ ⊢[PRAAx] positivePivots H b) →
    (Γ ⊢[PRAAx] symmetric J j) → (Γ ⊢[PRAAx] positivePivots J j) →
    (Γ ⊢[PRAAx] v.valid X X' E F F' j t a M σ) →
    (Γ ⊢[PRAAx] w.valid X' X E F' F j t a M τ) →
    (Γ ⊢[PRAAx] X.valid P H U V J O b j t e τ T M N f) →
    (Γ ⊢[PRAAx] X'.valid P H U V J O b j t e σ T M N f) →
    (Γ ⊢[PRAAx] X.compatible X' H U V K b e) →
    (Γ ⊢[PRAAx] matEq U V b b) →
    (Γ ⊢[PRAAx] le z (X.minorValue H b e)) → (Γ ⊢[PRAAx] le z (X'.minorValue H b e)) →
    (Γ ⊢[PRAAx] le one D ⋏ gain D (x.cut.traceGauge M N f c d)
      (y.cut.traceGauge M N f c' d') T z one) := by
  intro h b e j J D X X' ic basis pow hj ij hu hv ho hb sp pp sh ph sj pj
    forward back left right eq same mx my
  have hh := Common.one_le_mul _ _ Common.one_le_two hf
  have reg := price.andE₁
  have joint := s.joint_power x y Y hh hm price ic basis pow hj ij hu hv ho
    sp pp sh ph sj pj left right eq
  have int := integer_traceForm (integer_basis_trace reg.andE₂.andE₁ ic basis) ij
  ipra_rcases joint as ⟨px,py,power,pos⟩
  exact .andI pos (s.diagonal_gauges x y Y v w hf hm hn hc hc' price price' int sj pj
    hb sp pp sh ph forward back left right eq same mx my px py power)

#print axioms diagonal_gain

end LeanProofs.IPRA.Analysis.PairedDiscriminants.TracePair
