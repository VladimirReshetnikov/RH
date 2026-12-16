import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalGridWitness

/-! # Read a column family as a square array of dual blocks -/

set_option autoImplicit false
set_option maxHeartbeats 960000
set_option maxRecDepth 11000

namespace LeanProofs.IPRA.Analysis.RationalGrid

open_ipra
open GaussianRationalRowIndependence (transpose subst_transpose)
open GaussianRationalSyntheticBounds (natCode subst_natCode)
open RationalBlockSchur (blk subst_blk)
open RationalDeterminantPrimeIntegral (integerMatrix subst_integerMatrix)
open RationalIntegralBlocks (integerBasis integerRect subst_integerBasis subst_integerRect)
open RationalLocalInversion (scaleMat subst_scaleMat scaleMat_mul_right scaleMat_congr_matEq)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub subst_matSub matMul_sub_right matSub_congr_matEq)
open RationalSkew (weighted subst_weighted)
open RationalStarAlgebraTraceForm (regRep subst_regRep regRep_congr_matEq regRep_sub
  isCommRatAlg subst_isCommRatAlg inRegAlg subst_inRegAlg inRegAlg_regRep blockMetric subst_blockMetric)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {E a h L B δ M x y z N i j R S X : PTm n}
open RationalCosetCode (Family witness subst_witness congruent subst_congruent)
open RationalIntegralBlocks (integer_mul integer_regular)
open RationalDivision (rationalEq_refl)
variable {F : Family}

def entries (F : Family) : PTm 2 :=
  let u := fstT (var 1)
  let v := sndT (var 1)
  represent (fstT u) (sndT u) (fstT v) (inst2 F.points (var 0) (sndT v))

def array (F : Family) (E L N h x : PTm n) :=
  assemble (entries F) N h (pairT (pairT E L) (pairT h x))

ipra_subst array [subst_assemble,subst_pairT]

theorem entry_at (F : Family) (E L h i x : PTm n) :
    Γ ⊢[PRAAx] inst2 (entries F) i (pairT (pairT E L) (pairT h x)) ≐
      represent E L h (inst2 F.points i x) := by
  rw [inst2]
  simp [entries,subst_represent,subst_inst2]
  ipra_rw [fst_pair (pairT E L) (pairT h x),snd_pair (pairT E L) (pairT h x),
    fst_pair E L,snd_pair E L,fst_pair h x,snd_pair h x] using [subst_represent,subst_inst2]

theorem array_at (F : Family) (E L h x : PTm n) (hi : Γ ⊢[PRAAx] lt i N)
    (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] matEq (blk (array F E L N h x) i j h)
      (represent E L h (inst2 F.points (N*i+j) x)) h h := by
  have e := read (entries F) (pairT (pairT E L) (pairT h x)) h hi hj
  ipra_rw [entry_at] at e using [subst_matEq]
  exact e

theorem quotient_at (F : Family) (E L x y : PTm n)
    (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N) :
    let d := inst1 F.width x
    Γ ⊢[PRAAx] matEq (blk (quotient F E L N x y) i j d)
      (represent E L d (point F (N*i+j) x y)) d d := by
  have e := read (blocks F) (pairT (pairT E L) (pairT x y)) (inst1 F.width x) hi hj
  ipra_rw [block_at] at e using [subst_matEq]
  exact e

#print axioms array_at
#print axioms quotient_at

end LeanProofs.IPRA.Analysis.RationalGrid
