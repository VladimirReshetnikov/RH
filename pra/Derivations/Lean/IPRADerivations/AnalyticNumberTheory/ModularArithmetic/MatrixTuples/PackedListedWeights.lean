import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedHighKey
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedLiftShape

/-! # Restricting signed weights to units with listed signatures

The filter reads a canonical lift at the precision used for the
trace match. It keeps the original signed value once, even when
the same signature occurs in several rows of the family. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 25400

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra


open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.FiniteKeyLookup (contains subst_contains)
open RationalGaussianEmbedding (scalarZero subst_scalarZero)
open RationalMatrixAlgebra (condVal subst_condVal condVal_one condVal_zero)
open RationalMatrixValuation (traceSignature subst_traceSignature)
open RationalSplitColumn (rationalEvaluation)

variable {n : ℕ} {Γ : List (Fm PTm n)} {G W : PTm 2} {p a m h u R x i j L Y : PTm n}

def listedValue (G : PTm 2) (p a m h L z Y D : PTm n) :=
  let b := traceSignature p (signatureDepth a m h) m (m+a) Y
  let unit := frameTest p m m (localPack p one m m Y)
  condVal (eqb unit one) (condVal (contains (highKey G) L z b) D scalarZero) scalarZero

ipra_subst listedValue [subst_condVal,subst_frameTest,subst_localPack,subst_contains,
  subst_traceSignature,subst_signatureDepth,subst_scalarZero]

def listedArgs (L z w : PTm n) := pairT (pairT L z) w

ipra_subst listedArgs [subst_pairT]

def listedLiftArgs (p a m h : PTm n) := pairT (pw p (signatureDepth a m h)) m

ipra_subst listedLiftArgs [subst_pairT,subst_signatureDepth,subst_ap2]

def listedWeights (G W : PTm 2) : PTm 2 :=
  let z := sndT (fstT (var 1))
  let t := fstT (fstT z)
  let dim := sndT (fstT z)
  let p := fstT t
  let a := sndT t
  let m := fstT dim
  let h := sndT dim
  listedValue G p a m h (fstT (fstT (var 1))) z (inst2 deepLifts (var 0) (listedLiftArgs p a m h))
    (inst2 W (var 0) (sndT (var 1)))

theorem deepLifts_at_signature (p a m h i : PTm n) :
    Γ ⊢[PRAAx] inst2 deepLifts i (listedLiftArgs p a m h) ≐
      rationalLift (pw p (signatureDepth a m h)) m m i := by
  ipra_eval! [deepLifts,listedLiftArgs,subst_rationalLift,subst_signatureDepth]

theorem listedWeights_at (G W : PTm 2) (p a m h u R x L w i : PTm n) :
    let z := readingContext p a m h u R x
    Γ ⊢[PRAAx] inst2 (listedWeights G W) i (listedArgs L z w) ≐
      listedValue G p a m h L z (inst2 deepLifts i (listedLiftArgs p a m h)) (inst2 W i w) := by
  unfold readingContext
  ipra_eval! [listedWeights,listedArgs,subst_listedValue,subst_inst2,subst_listedLiftArgs]
  have lift : inst2 deepLifts i (listedLiftArgs p a m h) =
      rationalLift (fstT (listedLiftArgs p a m h)) (sndT (listedLiftArgs p a m h))
        (sndT (listedLiftArgs p a m h)) i := by simp [inst2,deepLifts]
  rw [lift]
  exact Prf.eqRefl _

theorem listedValue.hit (D : PTm n) (hj : Γ ⊢[PRAAx] lt j L)
    (unit : Γ ⊢[PRAAx] frameTest p m m (localPack p one m m Y) ≐ one)
    (eq : Γ ⊢[PRAAx] traceSignature p (signatureDepth a m h) m (m+a) Y ≐
      traceSignature p (signatureDepth a m h) m (m+a) (rationalEvaluation m h u R (inst2 G j x))) :
    Γ ⊢[PRAAx] listedValue G p a m h L (readingContext p a m h u R x) Y D ≐ D :=
  (condVal_one (eqb_of_eq unit)).eqTrans (condVal_one (highKey.hit hj eq))

#print axioms deepLifts_at_signature
#print axioms listedWeights_at
#print axioms listedValue.hit

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
