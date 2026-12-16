import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalMomentRank
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalEqualTermRank
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceLiftGain
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceEntry
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceLabels
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceRank

/-! # A mixed table entry and its rank-zero bound from the normalized lift -/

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
open RationalMetricGraph (topForm powerBasis integer_traceForm)
open RationalStarAlgebraTraceForm (traceForm)
open RationalSymmetricFactorization (symmetric positivePivots)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {H U V N f c d c' d' τ σ M T O t E F F' K J₀ l : PTm n}
variable {P₀ G₀ u r g R S A B L W : PTm n}

theorem mixed_entry (s : TracePair n) (x y : Side n) (Y k : PTm n) (v w : Side.Frame n)
    (hf : Γ ⊢[PRAAx] le one f) (hm : Γ ⊢[PRAAx] le one M) (hn : Γ ⊢[PRAAx] le one N)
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
    let a := u*h
    let P := traceForm (s.trace h) P₀ s.v h
    let G := traceForm (s.trace h) G₀ u h
    (Γ ⊢[PRAAx] integerMatrix s.C h) → (Γ ⊢[PRAAx] integerBasis s.E h) →
    (Γ ⊢[PRAAx] powerBasis s.E h) →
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
    (Γ ⊢[PRAAx] X.lifted P H U V J O b j t e τ T M N f R A r a) →
    (Γ ⊢[PRAAx] X'.lifted P H U V J O b j t e σ T M N f S B (g*h) a) →
    (Γ ⊢[PRAAx] X.compatible X' H U V K b e) →
    (Γ ⊢[PRAAx] differenceIdentity P H U V A B G w.move R S L W a b r (g*h)) →
    (Γ ⊢[PRAAx] matEq U V b b ⟶ (x.cut.term ≐ zero ⋎ y.cut.term ≐ zero)) →
    (Γ ⊢[PRAAx] (s.row x y J₀ l t M N T f k c d c' d').rankedEntry) := by
  intro h b e j J X X' a P G ic basis pow hj ij hu hv ho hp hg ig hB hw hs hb sp pp sh ph sj pj
    forward back iso iso' left right eq link off
  have rk := X.trace_rank hf price.andE₁.andE₁ hu hv sp pp left.andE₁
  have labels := X.trace_labels X' hf sp pp sh ph left.andE₁ right.andE₁ eq rk.andE₁ rk.andE₂ off
  have gain := s.lift_gain x y Y v w hf hm hn price price' ic basis pow hj ij hu hv ho
    hp hg ig hB hw hs hb sp pp sh ph sj pj forward back iso iso' rk.andE₂ left right eq link
  have clear := Prf.andI ht (.andI (X.clearing left.andE₁) (X'.clearing right.andE₁))
  have vanishing := s.equal_term_flags x y Y hf price price' hu hv sp pp sh ph
    left.andE₁ right.andE₁ eq off
  exact PairRow.ranked_of_vanishing (.andI gain.andE₁ (.andI clear (.andI labels gain.andE₂)))
    vanishing

#print axioms mixed_entry

end LeanProofs.IPRA.Analysis.PairedDiscriminants.TracePair
