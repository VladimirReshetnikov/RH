import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFlagMotionCharacters
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPerpendicularTransport
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFlagSelectedSign

/-! # Pull the flag character criterion back along a frame correction

A field-linear isometry DX and an invertible field-linear X suffice.
Recover linearity of D and nonsingularity of the pulled-back form
without any extra assumptions on D. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 25000

namespace LeanProofs.IPRA.Analysis.RationalTailSystem

open_ipra
open GaussianRationalRowIndependence (transpose)
open RationalBlockAlgebraDeterminant
open RationalBlockTriangular (zeroMat)
open RationalCayley (perpendicular perpendicular_pair)
open RationalDivision (rationalEq_symm)
open RationalLiftChainExchange (metricGram_right_factor metricGram_congr_matEq)
open RationalLocalSmith (nonzero_multiply_iff)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram)
open RationalPositiveDefiniteInverse (ratInv ratInv_mul_right)
open RationalPrimeValuation (nonzero)
open RationalPrimeValuationOrder (nonzero_of_rationalEq)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalStarAlgebraTraceForm

variable {n : ℕ} {Γ : List (Fm PTm n)} {E a C F X D T G K u h s d : PTm n}

def pulledForm (T G D u h : PTm n) :=
  let d := u*h
  matMul (starAdjoint T D u u h) (matMul G D d d d) d d d

theorem correction_linear (comm : Γ ⊢[PRAAx] isCommRatAlg E a h)
    (lin : Γ ⊢[PRAAx] isBlockAlgMat E a u u h X)
    (nx : Γ ⊢[PRAAx] nonzero (determinant X (u*h)))
    (move : Γ ⊢[PRAAx] isBlockAlgMat E a u u h (matMul D X (u*h) (u*h) (u*h))) :
    Γ ⊢[PRAAx] isBlockAlgMat E a u u h D := by
  let m := u*h
  have fact := matEq_trans (matMul_assoc D X (ratInv X m) m m m m)
    (matEq_trans (matMul_congr_right D m m m (ratInv_mul_right X m nx)) (matMul_id_right D m m))
  exact isBlockAlgMat_congr_matEq fact
    (isBlockAlgMat_matMul comm.andE₁ move (isBlockAlgMat_ratInv comm lin nx))

private theorem middle_nonzero {H : PTm n} (nz : Γ ⊢[PRAAx] nonzero (determinant H d))
    (iso : Γ ⊢[PRAAx] matEq (metricGram G X d d) H d d) :
    Γ ⊢[PRAAx] nonzero (determinant G d) := by
  have gram := nonzero_of_rationalEq nz (determinant_congr_matEq _ _ d iso)
  have left := ((nonzero_multiply_iff _ _).iffMp (nonzero_of_rationalEq gram
    (rationalEq_symm (determinant_matMul (matMul (transpose X d d) G d d d) X d)))).andE₁
  exact ((nonzero_multiply_iff _ _).iffMp (nonzero_of_rationalEq left
    (rationalEq_symm (determinant_matMul (transpose X d d) G d)))).andE₂

theorem pullback_nonsingular (trace : Γ ⊢[PRAAx] nonzero (determinant T h))
    (nz : Γ ⊢[PRAAx] nonzero (determinant G (u*h))) :
    let m := u*h
    let H := traceForm T G u h
    (Γ ⊢[PRAAx] matEq (metricGram H (matMul D X m m m) m m) H m m) →
    (Γ ⊢[PRAAx] nonzero (determinant (pulledForm T G D u h) m)) := by
  intro m H iso
  have step := matEq_trans (metricGram_right_factor H D X m m m)
    (metricGram_congr_matEq (traceForm_pullback_starAdjoint T G D u u h trace) (matEq_refl X m m))
  have ok := middle_nonzero (trace_nonsingular trace nz) (matEq_trans (matEq_symm step) iso)
  exact ((nonzero_multiply_iff _ _).iffMp (nonzero_of_rationalEq ok
    (rationalEq_symm (determinant_traceForm T (pulledForm T G D u h) u h)))).andE₂

/-- Direct agreement and sign cancellation give the same probes. -/
inductive MotionEvidence (Γ : List (Fm PTm n)) (E a H A B u s h : PTm n) : Prop where
  | characters (agree : Γ ⊢[PRAAx] motionCharacters E a H A B u s h)
  | signs {M m : PTm n} (kept : Γ ⊢[PRAAx] neg (matEq M (zeroMat m m) m m))
      (laws : Γ ⊢[PRAAx] selectedSign E a H A B u s h M m)

theorem probes_of_pullback (field : Γ ⊢[PRAAx] isRatField E a h)
    (star : Γ ⊢[PRAAx] isStarAlg E a C h)
    (trace : Γ ⊢[PRAAx] nonzero (determinant (basisTraceGram E C h) h))
    (form : Γ ⊢[PRAAx] isBlockHermitian E a C u h G)
    (nz : Γ ⊢[PRAAx] nonzero (determinant G (u*h)))
    (std : Γ ⊢[PRAAx] isBlockAlgMat E a u (s+one) h F)
    (lin : Γ ⊢[PRAAx] isBlockAlgMat E a u u h X)
    (nx : Γ ⊢[PRAAx] nonzero (determinant X (u*h))) :
    let d := u*h
    let T := basisTraceGram E C h
    let H := traceForm T G u h
    let A := matMul X F d d (s*h+h)
    let R := traceForm T (pulledForm T G D u h) u h
    (Γ ⊢[PRAAx] isBlockAlgMat E a u u h (matMul D X d d d)) →
    (Γ ⊢[PRAAx] matEq (metricGram H (matMul D X d d d) d d) H d d) →
    (Γ ⊢[PRAAx] matEq (matMul D F d d (s*h+h)) F d (s*h+h)) →
    (Γ ⊢[PRAAx] perpendicular H F F d (s*h) (s*h+h)) →
    MotionEvidence Γ E a R A F u s h →
    (Γ ⊢[PRAAx] fieldProbes A F u s h) := by
  intro d T H A R move iso fix perp agree
  have corr := correction_linear star.andE₁ lin nx move
  have herm := isBlockHermitian_pullback E a C u u h G D star trace form corr
  have size : Γ ⊢[PRAAx] s*h+h ≐ (s+one)*h := by ipra_ring
  have image := RationalBlockRank.field_compose star.andE₁.andE₁ lin std
    (.eqRefl d) (.eqRefl d) size
  have pair := perpendicular_pair (le_add_right (s*h) h) iso fix
    (traceForm_pullback_starAdjoint T G D u u h trace) perp
  have det := pullback_nonsingular trace nz iso
  cases agree with
  | characters ok => exact probes_of_motions field star trace herm det image std pair.andE₁ pair.andE₂ ok
  | signs kept laws => exact probes_of_first_sign field star trace herm det image std kept pair.andE₁ pair.andE₂ laws

#print axioms correction_linear
#print axioms pullback_nonsingular
#print axioms probes_of_pullback

end LeanProofs.IPRA.Analysis.RationalTailSystem
