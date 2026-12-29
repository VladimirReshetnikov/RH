import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedScalarMatch
import IPRADerivations.Foundations.FiniteKeyMembership

/-! # Searching the high precision signatures of a local family

Use the same reading context as the coarser splitting tests.
The search only checks whether a signature occurs, so repetitions
of a prototype have no effect on the result. -/

set_option autoImplicit false
set_option maxHeartbeats 1080000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra


open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.FiniteKeyLookup
open RationalMatrixValuation (traceSignature subst_traceSignature)
open RationalSplitColumn (rationalEvaluation subst_rationalEvaluation)

variable {n : ℕ} {Γ : List (Fm PTm n)} {G : PTm 2} {p a m h u R x i L b : PTm n}

def highKey (G : PTm 2) : PTm 2 :=
  let z := fstT (fstT (var 1))
  let dim := sndT (fstT (var 1))
  traceSignature (fstT z) (signatureDepth (sndT z) (fstT dim) (sndT dim))
    (fstT dim) (fstT dim + sndT z) (localFamily G)

theorem highKey_at (G : PTm 2) (p a m h u R x i : PTm n) :
    Γ ⊢[PRAAx] inst2 (highKey G) i (readingContext p a m h u R x) ≐
      traceSignature p (signatureDepth a m h) m (m+a) (rationalEvaluation m h u R (inst2 G i x)) := by
  unfold readingContext
  ipra_eval! [highKey,localFamily,subst_traceSignature,subst_signatureDepth,subst_rationalEvaluation,
    subst_inst2]

theorem highKey.hit (hi : Γ ⊢[PRAAx] lt i L)
    (eq : Γ ⊢[PRAAx] b ≐
      traceSignature p (signatureDepth a m h) m (m+a) (rationalEvaluation m h u R (inst2 G i x))) :
    Γ ⊢[PRAAx] contains (highKey G) L (readingContext p a m h u R x) b ≐ one :=
  contains_of_hit hi ((highKey_at _ _ _ _ _ _ _ _ _).eqTrans eq.eqSymm)

theorem highKey.spec (yes :
    Γ ⊢[PRAAx] contains (highKey G) L (readingContext p a m h u R x) b ≐ one) :
    let j := lookup (highKey G) L (readingContext p a m h u R x) b
    Γ ⊢[PRAAx] lt j L ⋏ b ≐
      traceSignature p (signatureDepth a m h) m (m+a) (rationalEvaluation m h u R (inst2 G j x)) := by
  have ok := contains_spec yes
  exact .andI ok.andE₁ (ok.andE₂.eqSymm.eqTrans (highKey_at _ _ _ _ _ _ _ _ _))

#print axioms highKey_at
#print axioms highKey.hit
#print axioms highKey.spec

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
