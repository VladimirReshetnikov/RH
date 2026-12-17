import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFlagIsometry
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalFlagSign
import IPRADerivations.Core.InductTactics

/-! # A sign change suffices for the flag probes

At a common motion with trace difference one half, ask only that
the matrix contribution equals its negative. The test can therefore
use cancellation over the rationals. -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 26000

namespace LeanProofs.IPRA.Analysis.RationalTailSystem

open_ipra
open RationalBlockAlgebraDeterminant
open RationalBlockTriangular (zeroMat matNeg subst_zeroMat subst_matNeg)
open RationalCayley (perpendicular subst_perpendicular)
open RationalCharacterTest (halfTurn)
open RationalDivision (divide subtract)
open RationalMatrixAlgebra
open RationalNaturalScaling (zero_of_self_negative)
open RationalPrimeValuation (nonzero subst_nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant subst_determinant)
open RationalStarAlgebraTraceForm
open RationalSupMetric (denominatorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E a C G H A B U V W u s j h M m : PTm n}

def signTwistAt (E a H A B u j h M m : PTm n) :=
  let S := fun X : PTm n => Syn.shift (Syn.shift (Syn.shift X))
  Fm.all (Fm.all (Fm.all
    (jointMotion (S E) (S a) (S H) (S A) (S B) (var 2) (var 1) (var 0) (S u) (S j) (S h) ⟶
      signDifference (S A) (S B) (var 2) (var 1) (S u*S h) (S j*S h) (S h) ⟶
      matEq (S M) (matNeg (S M) (S m) (S m)) (S m) (S m))))

def signTwists (E a H A B u s h M m : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift s) ⟶
    signTwistAt (Syn.shift E) (Syn.shift a) (Syn.shift H) (Syn.shift A)
      (Syn.shift B) (Syn.shift u) (var 0) (Syn.shift h) (Syn.shift M) (Syn.shift m))

ipra_subst signTwistAt [Syn.shift_subst,Syn.subst_shift,subst_jointMotion,subst_signDifference,
  subst_matEq,subst_matNeg]
ipra_subst signTwists [Syn.shift_subst,Syn.subst_shift,subst_signTwistAt]

theorem zero_of_sign (law : Γ ⊢[PRAAx] signTwistAt E a H A B u j h M m)
    (move : Γ ⊢[PRAAx] jointMotion E a H A B U V W u j h)
    (sign : Γ ⊢[PRAAx] signDifference A B U V (u*h) (j*h) h) :
    Γ ⊢[PRAAx] matEq M (zeroMat m m) m m := by
  apply zero_of_self_negative
  ipra_elims law at [U,V,W] with [move,sign] using [signTwistAt,subst_jointMotion,
    subst_signDifference,subst_matEq,subst_matNeg]

theorem test_of_sign (star : Γ ⊢[PRAAx] isStarAlg E a C h)
    (trace : Γ ⊢[PRAAx] nonzero (determinant (basisTraceGram E C h) h))
    (form : Γ ⊢[PRAAx] isBlockHermitian E a C u h G)
    (nz : Γ ⊢[PRAAx] nonzero (determinant G (u*h)))
    (ha : Γ ⊢[PRAAx] isBlockAlgMat E a u (s+one) h A)
    (pos : Γ ⊢[PRAAx] lt j s)
    (both : Γ ⊢[PRAAx] fieldShear E a A B U V u j h)
    (kept : Γ ⊢[PRAAx] neg (matEq M (zeroMat m m) m m)) :
    let H := traceForm (basisTraceGram E C h) G u h
    (Γ ⊢[PRAAx] perpendicular H A A (u*h) (s*h) (s*h+h)) →
    (Γ ⊢[PRAAx] perpendicular H B B (u*h) (s*h) (s*h+h)) →
    (Γ ⊢[PRAAx] signTwistAt E a H A B u j h M m) →
    (Γ ⊢[PRAAx] denominatorOf (subtract
      (rootTrace A U (u*h) (j*h) h) (rootTrace B V (u*h) (j*h) h)) ≐ one) := by
  intro H pa pb law
  let t := divide halfTurn (subtract
    (rootTrace A U (u*h) (j*h) h) (rootTrace B V (u*h) (j*h) h))
  have move := motion_of_shear star trace form nz ha pos (scale_field_shear t both) pa pb
  exact (root_cases A B U V (u*h) (j*h) h).orE Prf.hyp0
    (.botE _ (kept.wk.impE (zero_of_sign law.wk move.wk Prf.hyp0)))

private theorem next_bound (pos : Γ ⊢[PRAAx] lt j s) :
    Γ ⊢[PRAAx] lt (j+one) (s+one) := by ipra_le! with [pos]

theorem probes_of_signs (field : Γ ⊢[PRAAx] isRatField E a h)
    (star : Γ ⊢[PRAAx] isStarAlg E a C h)
    (trace : Γ ⊢[PRAAx] nonzero (determinant (basisTraceGram E C h) h))
    (form : Γ ⊢[PRAAx] isBlockHermitian E a C u h G)
    (nz : Γ ⊢[PRAAx] nonzero (determinant G (u*h)))
    (ha : Γ ⊢[PRAAx] isBlockAlgMat E a u (s+one) h A)
    (hb : Γ ⊢[PRAAx] isBlockAlgMat E a u (s+one) h B)
    (kept : Γ ⊢[PRAAx] neg (matEq M (zeroMat m m) m m)) :
    let H := traceForm (basisTraceGram E C h) G u h
    (Γ ⊢[PRAAx] perpendicular H A A (u*h) (s*h) (s*h+h)) →
    (Γ ⊢[PRAAx] perpendicular H B B (u*h) (s*h) (s*h+h)) →
    (Γ ⊢[PRAAx] signTwists E a H A B u s h M m) →
    (Γ ⊢[PRAAx] fieldProbes A B u s h) := by
  intro H pa pb laws
  dsimp only [H] at pa pb laws
  unfold fieldProbes
  ipra_enter [pos] with [field,star,trace,form,nz,ha,hb,pa,pb,kept,laws] using [
    subst_signTwists,subst_isRatField,subst_isStarAlg,subst_nonzero,subst_determinant,
    subst_basisTraceGram,subst_isBlockHermitian,subst_isBlockAlgMat,subst_perpendicular,
    subst_traceForm,subst_matEq,subst_zeroMat,neg]
  obtain ⟨both,eq⟩ := probe_shear field ha hb (next_bound pos)
  rw [eq]
  refine test_of_sign star trace form nz ha pos both kept pa pb ?_
  ipra_elim laws at (var 0) with [pos] using [signTwists,subst_signTwistAt]

#print axioms zero_of_sign
#print axioms test_of_sign
#print axioms probes_of_signs

end LeanProofs.IPRA.Analysis.RationalTailSystem
