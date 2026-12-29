import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedTraceAction
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedTranslatedMass
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalKeptTrace

/-! # The action matrices at the identity index

A multiplicative action turns the translated weights into traces
of the fixed list of retained actions against the representative.
The retained list does not depend on the representative. -/

set_option autoImplicit false
set_option maxHeartbeats 1580000
set_option maxRecDepth 26400

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra


open Primes (prime)
open LeanProofs.IPRA.Analysis
open RationalMatrixAlgebra (subst_matMul)
open RationalMatrixAverages (actionTraceWeights kept_trace subst_test)
open RationalArithmetic (subst_multiply)
open RationalMatrixFamilies (arguments subst_arguments kept)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A : PTm 2}
  {p a m h d y X : PTm n}

def identityActionArgs (t : PTm 2) (p a m h z c F d y : PTm n) :=
  let q := pw p (signatureDepth a m h)
  let v := keyArgs p a m h z zero zero zero (actionArgs c F d y)
  arguments (inst2 t (unit q m) v) d v y

ipra_subst identityActionArgs [subst_arguments,subst_inst2,subst_unit,subst_ap2,subst_signatureDepth,
  subst_keyArgs,subst_actionArgs]

theorem traceTable.identity (t : PTm 2) (z c F L : PTm n)
    (act : Γ ⊢[PRAAx] multiplicativeAction A (pw p (signatureDepth a m h)) m d y)
    (hx : Γ ⊢[PRAAx] lt X (keyCount p a m h)) :
    Γ ⊢[PRAAx] actionTraceWeights (kept t A) (identityTerms t (traceTable A))
      c F (inst2 A X y) d (keyCount p a m h) (identityActionArgs t p a m h z c F d y)
      (identityArgs t p a m h z (actionArgs c F d y) X L) := by
  unfold actionTraceWeights
  ipra_enter [hi] with [act,hx] using [subst_multiplicativeAction,subst_keyCount,subst_signatureDepth,
    subst_inst2,subst_multiply,subst_test,subst_matMul,subst_identityActionArgs,subst_identityArgs,
    subst_actionArgs,subst_ap2]
  ipra_scope i _ _ shifting [p,a,m,h,z,c,F,d,y]
  let q := pw p' (signatureDepth a' m' h')
  let v := keyArgs p' a' m' h' z' zero zero zero (actionArgs c' F' d' y')
  refine (identityTerms_at _ _ _ _ _ _ _ _ _ _ _).eqTrans ?_
  exact kept_trace t v (inst2 t (unit q m') v) (traceTable.product c' F' act hx hi)

#print axioms traceTable.identity

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
