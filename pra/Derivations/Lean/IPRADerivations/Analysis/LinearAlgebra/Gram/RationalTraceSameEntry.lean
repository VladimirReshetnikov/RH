import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceDiagonalGain
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceEntry
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceLabels

/-! # A diagonal table entry in the original field scale -/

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

theorem same_entry (s : TracePair n) (x y : Side n) (Y k : PTm n) (v w : Side.Frame n)
    (hf : Γ ⊢[PRAAx] le one f) (hm : Γ ⊢[PRAAx] le one M) (hn : Γ ⊢[PRAAx] le one N)
    (hc : Γ ⊢[PRAAx] le one c) (hc' : Γ ⊢[PRAAx] le one c')
    (ht : Γ ⊢[PRAAx] le one T)
    (price : Γ ⊢[PRAAx] s.priced x H (two*f) N c d)
    (price' : Γ ⊢[PRAAx] (s.replaceTests Y).priced y H (two*f) N c' d') :
    let h := two*f
    let b := s.v*h
    let e := two*h
    let j := l*h
    let J := traceForm (s.trace h) J₀ l h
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
    (Γ ⊢[PRAAx] (s.row x y J₀ l t M N T f k c d c' d').sameEntry z) := by
  intro h b e j J X X' ic basis pow hj ij hu hv ho hb sp pp sh ph sj pj
    forward back left right eq same mx my
  have labels := X.trace_same_label hf sp pp left same
  have gain := s.diagonal_gain x y Y v w hf hm hn hc hc' price price' ic basis pow hj ij hu hv ho
    hb sp pp sh ph sj pj forward back left right eq same mx my
  have clear := Prf.andI ht (.andI (X.clearing left) (X'.clearing right))
  exact .andI gain.andE₁ (.andI clear (.andI labels gain.andE₂))

#print axioms same_entry

end LeanProofs.IPRA.Analysis.PairedDiscriminants.TracePair
