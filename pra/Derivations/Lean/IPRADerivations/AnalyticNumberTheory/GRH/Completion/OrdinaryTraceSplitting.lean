import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryTraceSplitPrime
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.FramePrimeSplitting

/-! # A nontrivial commuting projector on the ordinary trace order

Start with a nonzero proper invariant subspace. The level supplies a
prime above the requested bound and a row at the precision determined
by one scalar. If a split quotient is integral and has the prescribed
residue path at this row, the commuting projector on the original
space is nonzero and proper. -/

set_option autoImplicit false
set_option maxHeartbeats 2415000
set_option maxRecDepth 41500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryTraceOrder

open_ipra

open LeanProofs.IPRA.Analysis
open Primes (prime)
open ModularArithmetic.PackedRectangle (readPrecision pathReduction quotient_prime_split)
open RationalBlockAlgebraDeterminant (isBlockAlgMat)
open RationalBlockTriangular (zeroMat)
open RationalCharacteristicVariation (blockTranslate)
open RationalIndependentColumns (idempotent)
open RationalPrimeSplitting (resolve resolved)
open RationalMatrixAlgebra (matMul matEq identityMat integralRect)
open RationalSplitColumn (unitBasisEigenrow rationalEvaluation)

variable {n : ℕ} {Γ : List (Fm PTm n)} {b m i A P K X Y : PTm n}

theorem level_split_test (z F : PTm n) (steps : PTm 2) (x k B D R : PTm n)
    (hb : Γ ⊢[PRAAx] prime b) (hm : Γ ⊢[PRAAx] le two m) (hi : Γ ⊢[PRAAx] lt i m)
    (ha : let T := levelTables z
      Γ ⊢[PRAAx] isBlockAlgMat T.E T.a b b T.dim A)
    (hP : let T := levelTables z
      Γ ⊢[PRAAx] isBlockAlgMat T.E T.a b b T.dim P)
    (idem : Γ ⊢[PRAAx] idempotent P (b*(levelTables z).dim))
    (stable : let r := b*(levelTables z).dim
      Γ ⊢[PRAAx] matEq (matMul P (matMul A P r r r) r r r) (matMul A P r r r) r r)
    (live : let r := b*(levelTables z).dim
      Γ ⊢[PRAAx] neg (matEq P (zeroMat r r) r r))
    (proper : let r := b*(levelTables z).dim
      Γ ⊢[PRAAx] neg (matEq P (identityMat r) r r))
    (mem : let T := levelTables z
      Γ ⊢[PRAAx] isBlockAlgMat T.E T.a m m T.dim K)
    (hx : let T := levelTables z
      Γ ⊢[PRAAx] isBlockAlgMat T.E T.a m b T.dim X)
    (act : let h := (levelTables z).dim
      Γ ⊢[PRAAx] matEq (matMul K X (m*h) (m*h) (b*h))
        (matMul X A (m*h) (b*h) (b*h)) (m*h) (b*h))
    (sec : let h := (levelTables z).dim
      Γ ⊢[PRAAx] matEq (matMul X Y (m*h) (b*h) (m*h)) (identityMat (m*h)) (m*h) (m*h)) :
    let T := levelTables z
    let p := splitPrime z F
    let t := resolve A P b T.dim
    let Z := RationalPrimeSplitting.shift T.dim t
    let a := readPrecision p (blockTranslate K Z m T.dim) (m*T.dim) (b*T.dim) zero
    ∃ L, Γ ⊢[PRAAx] prime p ⋏ lt F p ⋏ unitBasisEigenrow p a T.E T.a T.dim L ⋏
      ((integralRect p (rationalEvaluation m T.dim T.a L K) m m ⋏
        pathReduction steps p m i x k B D R (rationalEvaluation m T.dim T.a L K)) ⟶
        resolved T.E T.a A b T.dim t) := by
  intro T p t Z a
  obtain ⟨L,h⟩ := split_at_level (Γ := Γ) z F a
  ipra_obtain ⟨hp,big,row⟩ := h
  have field := tables_field (Γ := Γ) (binaryIndex z) (ternaryIndex z)
  have hh := (marked_tables (Γ := Γ) (binaryIndex z) (ternaryIndex z)).andE₁.andE₁
  refine ⟨L,.andI hp (.andI big (.andI row ?_))⟩
  ipra_enter [loc] with [field,hh,hb,ha,hP,idem,stable,live,proper,mem,hx,act,sec,hp,hm,hi,row]
  exact quotient_prime_split field hh hb ha hP idem stable live proper mem hx act sec hp hm hi row
    loc.andE₁ loc.andE₂

#print axioms level_split_test

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryTraceOrder
