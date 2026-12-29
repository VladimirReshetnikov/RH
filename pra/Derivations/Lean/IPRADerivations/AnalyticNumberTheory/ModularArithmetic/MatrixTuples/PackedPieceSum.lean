import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedPieceTest
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedUnitTrace
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalWeightedReindex

/-! # Translation invariance of a weighted finite test

Fix a nonempty piece and a label. On the space at the scaled level
suppose the given unit acts by left and right multiplication and
commutes with the outside operator. The sum of the tests of the
residues, weighted by the traces of the corresponding operators,
then agrees with the sum for the translated residues. -/

set_option autoImplicit false
set_option maxHeartbeats 1830000
set_option maxRecDepth 26700

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra


open Primes (prime)
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations
open RationalIntegralProjection (traceWeights subst_traceWeights)
open RationalMatrixAlgebra
open RationalMatrixAverages (weighted subst_weighted weightedCorresponds weighted_reindex)
open RationalMatrixHorner (coefficientsIntegral subst_coefficientsIntegral)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F V : PTm 2}
  {p a m d y z W T i R s u O : PTm n}

def traceReader : PTm 2 := MasterCertificate.entry (var 1) (var 0)

def pieceSum (F V J : PTm 2) (p a m d y z W T U O s u t x : PTm n) :=
  let N := size (pieceModulus p a) m m
  weighted traceReader (pieceBody F J) N (traceWeights V O s N u) (pieceData p a m d y z W T U t x) t

ipra_subst pieceSum [subst_weighted,subst_size,subst_pieceModulus,subst_traceWeights,subst_pieceData]

theorem traceReader_at (i w : PTm n) :
    Γ ⊢[PRAAx] inst2 traceReader i w ≐ MasterCertificate.entry w i := by
  ipra_eval [traceReader,MasterCertificate.subst_entry]

theorem pieceSum_shift (J : PTm 2) (t x : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hf : Γ ⊢[PRAAx] coefficientsIntegral F p d y)
    (h : Γ ⊢[PRAAx] pieceClass F p a m d y z W T i)
    (hr : let b := shearCandidateWidth p a (a+one) m z
      Γ ⊢[PRAAx] lt R (size p b (monus m b)))
    (v : Γ ⊢[PRAAx] actsByUnit V (pieceModulus p a) m (pieceUnit p a m z W T R) s u)
    (comm : let A := inst2 V (pieceUnit p a m z W T R) u
      Γ ⊢[PRAAx] matEq (matMul O A s s s) (matMul A O s s s) s s) :
    Γ ⊢[PRAAx] matEq (pieceSum F V J p a m d y z W T (unit p m) O s u t x)
      (pieceSum F V J p a m d y z W T (pieceShift p a m z R) O s u t x) t t := by
  have b := pieceClass.basis R hp h
  dsimp only at hr comm
  unfold pieceSum
  refine weighted_reindex (pieceClass.permutation R hp h) ?_
  unfold weightedCorresponds piecePermutation
  ipra_enter [hj] with [hp,hf,hr,b,v,comm] using [Fermat.subst_prime,subst_coefficientsIntegral,
    subst_shearCandidateWidth,subst_ap2,subst_basisChange,subst_actsByUnit,subst_pieceModulus,
    subst_pieceUnit,subst_pieceInverse,subst_matMul,subst_inst2,subst_matEq,subst_traceWeights,
    subst_conjugateData,subst_size,subst_pieceData,subst_unit,subst_pieceShift]
  ipra_scope j sh Δ shifting [a,W,T,t,x]
  ipra_rw [conjugateBody_at _ _ _ _ _] using [subst_inst2]
  refine .andI ?_ (matEq_of_eq ?_)
  · exact ipra_chain [traceReader_at _ _,actsByUnit.trace (pieceModulus_ge_two a' hp) b v comm hj,
      ← traceReader_at _ _]
  · exact ipra_chain [pieceBody_at _ _ _ _ _ _ _ _ _ _ _ _ _ _,
      pieceTerm_conjugate J W' T' t' x' hp hf hr hj,← pieceBody_at _ _ _ _ _ _ _ _ _ _ _ _ _ _]

#print axioms traceReader_at
#print axioms pieceSum_shift

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
