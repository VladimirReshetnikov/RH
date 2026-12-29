import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedSharedReading
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedAcceptedTable

/-! # The local matrix table and its polynomial records

Evaluate the rational family at one common row. A coefficient
record stores the common degree and the parameters of the test
for that representative. The last component is unused by the
coverage and integrality checks. -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 25300

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra


open LeanProofs.IPRA.Analysis
open RationalMatrixAlgebra (integralRect subst_integralRect)
open RationalMatrixHorner (coefficientsIntegral subst_coefficientsIntegral companionCoefficients)
open RationalMatrixValuation (traceSignature subst_traceSignature)
open RationalSplitColumn (rationalEvaluation subst_rationalEvaluation)

variable {n : ℕ} {Γ : List (Fm PTm n)} {G H : PTm 2} {p a m h u R L i j x : PTm n}

def readingContext (p a m h u R x : PTm n) :=
  pairT (pairT (pairT p a) (pairT m h)) (pairT (pairT u R) x)

ipra_subst readingContext [subst_pairT]

def localFamily (G : PTm 2) : PTm 2 :=
  let dim := sndT (fstT (var 1))
  let w := sndT (var 1)
  rationalEvaluation (fstT dim) (sndT dim) (fstT (fstT w)) (sndT (fstT w))
    (inst2 G (var 0) (sndT w))

def sharedTests (G H : PTm 2) : PTm 2 :=
  let z := fstT (fstT (var 1))
  let dim := sndT (fstT (var 1))
  let w := sndT (var 1)
  let y := representativeArgs (fstT z) (sndT z) (fstT dim) (sndT dim)
    (fstT (fstT w)) (sndT (fstT w)) (inst2 H (var 0) (sndT w)) (inst2 G (var 0) (sndT w))
  pairT (fstT dim + sndT z) (pairT y zero)

theorem localFamily_at (G : PTm 2) (p a m h u R x i : PTm n) :
    Γ ⊢[PRAAx] inst2 (localFamily G) i (readingContext p a m h u R x) ≐
      rationalEvaluation m h u R (inst2 G i x) := by
  unfold readingContext
  ipra_eval! [localFamily,subst_rationalEvaluation,subst_inst2]

theorem sharedTests_at (G H : PTm 2) (p a m h u R x i : PTm n) :
    Γ ⊢[PRAAx] inst2 (sharedTests G H) i (readingContext p a m h u R x) ≐
      pairT (m+a) (pairT (representativeArgs p a m h u R (inst2 H i x) (inst2 G i x)) zero) := by
  unfold readingContext
  ipra_eval! [sharedTests,subst_pairT,subst_representativeArgs,subst_inst2]

theorem localFamily_key (eq :
    let w := readingContext p a m h u R x
    Γ ⊢[PRAAx] splitKey (localFamily G) p a m w j ≐ splitKey (localFamily G) p a m w i) :
    Γ ⊢[PRAAx] traceSignature p (pieceDepth a) m (m+a) (rationalEvaluation m h u R (inst2 G j x)) ≐
      traceSignature p (pieceDepth a) m (m+a) (rationalEvaluation m h u R (inst2 G i x)) := by
  dsimp only [splitKey] at eq
  ipra_rw [localFamily_at G p a m h u R x j,localFamily_at G p a m h u R x i] at eq
    using [subst_traceSignature]
  exact eq

theorem acceptedRow.of_localFamily
    (iv : Γ ⊢[PRAAx] integralRect p (rationalEvaluation m h u R (inst2 G i x)) m m)
    (ok : let w := readingContext p a m h u R x
      let j := splitOwner (localFamily G) p a m L w i
      let y := representativeArgs p a m h u R (inst2 H j x) (inst2 G j x)
      let V := rationalEvaluation m h u R (inst2 G i x)
      Γ ⊢[PRAAx] coefficientsIntegral companionCoefficients p (m+a) y ⋏
        lt (polynomialChoice companionCoefficients p a m (m+a) y V) (shearCandidateSize p a (a+one) m)) :
    Γ ⊢[PRAAx] acceptedRow companionCoefficients (localFamily G) (sharedTests G H) p a m L
      (readingContext p a m h u R x) i := by
  dsimp only [acceptedRow,splitData]
  ipra_rw [localFamily_at,sharedTests_at] using [subst_integralRect,subst_coefficientsIntegral,
    subst_polynomialChoice,subst_fstT,subst_sndT]
  ipra_rw* [fst_pair,snd_pair] using [subst_coefficientsIntegral,subst_polynomialChoice,subst_fstT,subst_sndT]
  exact .andI iv ok

#print axioms localFamily_at
#print axioms sharedTests_at
#print axioms localFamily_key
#print axioms acceptedRow.of_localFamily

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
