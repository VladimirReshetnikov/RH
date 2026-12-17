import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTracePairGauges
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTracePairJoint
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceQuotient

/-! # The mixed gain from two lifts with unimodular coefficient pairing

The trace contributes the same power to the two upper bounds
and to the determinant of the divided pairing. The joint value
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
open RationalIndependentColumns (selectedRank)
open RationalMatrixTraceAndProjectors (matSub metricGram)
open RationalMetricGraph (topForm unitTop integer_traceForm)
open RationalStarAlgebraTraceForm (traceForm)
open RationalSymmetricFactorization (symmetric positivePivots)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {H U V N f c d c' d' τ σ M T O t E F F' K J₀ l : PTm n}
variable {P₀ G₀ u r g i R S A B L W : PTm n}

theorem lift_gain (s : TracePair n) (x y : Side n) (Y : PTm n) (v w : Side.Frame n)
    (hf : Γ ⊢[PRAAx] le one f) (hm : Γ ⊢[PRAAx] le one M) (hn : Γ ⊢[PRAAx] le one N)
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
    let a := u*h
    let P := traceForm (s.trace h) P₀ s.v h
    let G := traceForm (s.trace h) G₀ u h
    let m := two*(i*f)
    (Γ ⊢[PRAAx] integerMatrix s.C h) → (Γ ⊢[PRAAx] integerBasis s.E h) →
    (Γ ⊢[PRAAx] unitTop s.E h) →
    (Γ ⊢[PRAAx] isBlockAlgMat s.E s.a l l h J₀) → (Γ ⊢[PRAAx] integerMatrix J₀ j) →
    (Γ ⊢[PRAAx] isBlockAlgMat s.E s.a s.v s.v h U) →
    (Γ ⊢[PRAAx] isBlockAlgMat s.E s.a s.v s.v h V) →
    (Γ ⊢[PRAAx] isBlockAlgMat s.E s.a l s.v h O) →
    (Γ ⊢[PRAAx] isBlockAlgMat s.E s.a s.v s.v h P₀) →
    (Γ ⊢[PRAAx] isBlockAlgMat s.E s.a u u h G₀) → (Γ ⊢[PRAAx] integerMatrix G₀ a) →
    (Γ ⊢[PRAAx] isBlockAlgMat s.E s.a s.v u h B) →
    (Γ ⊢[PRAAx] isBlockAlgMat s.E s.a u u h w.move) →
    (Γ ⊢[PRAAx] isBlockAlgMat s.E s.a g u h S) →
    (Γ ⊢[PRAAx] le one b) →
    (Γ ⊢[PRAAx] symmetric P b) → (Γ ⊢[PRAAx] positivePivots P b) →
    (Γ ⊢[PRAAx] symmetric H b) → (Γ ⊢[PRAAx] positivePivots H b) →
    (Γ ⊢[PRAAx] symmetric J j) → (Γ ⊢[PRAAx] positivePivots J j) →
    (Γ ⊢[PRAAx] v.valid X X' E F F' j t a M σ) →
    (Γ ⊢[PRAAx] w.valid X' X E F' F j t a M τ) →
    (Γ ⊢[PRAAx] matEq (metricGram P U b b) H b b) →
    (Γ ⊢[PRAAx] matEq (metricGram P V b b) H b b) →
    (Γ ⊢[PRAAx] selectedRank P (matSub U V b b) b b ≐ m) →
    (Γ ⊢[PRAAx] X.lifted P H U V J O b j t e τ T M N f R A r a) →
    (Γ ⊢[PRAAx] X'.lifted P H U V J O b j t e σ T M N f S B (g*h) a) →
    (Γ ⊢[PRAAx] X.compatible X' H U V K b e) →
    (Γ ⊢[PRAAx] differenceIdentity P H U V A B G w.move R S L W a b r (g*h)) →
    (Γ ⊢[PRAAx] le one D ⋏ gain D (x.cut.traceGauge M N f c d)
      (y.cut.traceGauge M N f c' d') T (pw M (i*f)) (pw two (i*f))) := by
  intro h b e j J D X X' a P G m ic basis pow hj ij hu hv ho hp hg ig hB hw hs hb sp pp sh ph sj pj
    forward back iso iso' rank left right eq link
  have hh := Common.one_le_mul _ _ Common.one_le_two hf
  have reg := price.andE₁
  have joint := s.joint_power x y Y hh hm price ic basis pow hj ij hu hv ho
    sp pp sh ph sj pj left.andE₁ right.andE₁ eq
  have int := integer_traceForm (integer_basis_trace reg.andE₂.andE₁ ic basis) ij
  ipra_rcases joint as ⟨px,py,power,pos⟩
  have dim : Γ ⊢[PRAAx] m ≐ h*i := by unfold m h; ipra_ring
  have floor := X.trace_quotient X' w reg.andE₁ reg.andE₂.andE₁ ic basis pow hh
    reg.andE₂.andE₂.andE₁ hp hg ig dim hu hv hB hw hs hm sp pp iso back rank left right link
  exact .andI pos (s.pair_gauges x y Y v w hf hm hn price price' hu hv int sj pj hb sp pp sh ph
    iso iso' rank forward back left.andE₁ right.andE₁ eq px py power floor)

#print axioms lift_gain

end LeanProofs.IPRA.Analysis.PairedDiscriminants.TracePair
