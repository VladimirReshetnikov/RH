import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockHcat
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCyclicPowers

/-! # Rectangular Krylov matrices of block columns

Start with V and append T^i V at step i. If T and V are matrices
over the same rational algebra, so is every prefix. -/

set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option maxRecDepth 18500

namespace LeanProofs.IPRA.Analysis.RationalBlockKrylov

open_ipra


open RationalBlockAlgebraDeterminant
open RationalBlockMatrices (hcatMat subst_hcatMat)
open RationalBlockRank (hcat_field)
open RationalBlockTriangular (zeroMat subst_zeroMat)
open RationalCyclicAction (power subst_power power_zero power_succ)
open RationalMatrixAlgebra
open RationalStarAlgebraTraceForm (isRatAlg subst_isRatAlg)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E a T V m h : PTm n}

def iterate (T V b h i : PTm n) := matMul (power T b i) V b b h
ipra_subst iterate [subst_power,subst_matMul]

private def append : PTm 3 :=
  let x := var 2
  let b := fstT (sndT x)
  let h := sndT (sndT x)
  hcatMat (var 1) (iterate (fstT (fstT x)) (sndT (fstT x)) b h (var 0)) b (var 0*h) h

def orbit (T V b h s : PTm n) :=
  ap2 (rec2 (zeroMat (fstT (sndT (var 0))) zero) append) s (pairT (pairT T V) (pairT b h))

ipra_subst orbit [subst_ap2,subst_pairT]

theorem orbit_zero (T V b h : PTm n) :
    Γ ⊢[PRAAx] orbit T V b h zero ≐ zeroMat b zero := by
  refine (rec2_zero (zeroMat (fstT (sndT (var 0))) zero) append
    (pairT (pairT T V) (pairT b h))).eqTrans ?_
  ipra_eval! [subst_zeroMat]

theorem orbit_succ (T V b h i : PTm n) :
    Γ ⊢[PRAAx] orbit T V b h (succ i) ≐
      hcatMat (orbit T V b h i) (iterate T V b h i) b (i*h) h := by
  refine (rec2_succ (zeroMat (fstT (sndT (var 0))) zero) append i
    (pairT (pairT T V) (pairT b h))).eqTrans ?_
  ipra_eval! [append,orbit,subst_hcatMat,subst_iterate,PTm.subst_mul]

theorem iterate_zero (T V b h : PTm n) :
    Γ ⊢[PRAAx] matEq (iterate T V b h zero) V b h := by
  unfold iterate
  ipra_rw [power_zero] using [subst_matEq,subst_matMul]
  exact matMul_id_left _ _ _

theorem iterate_succ (T V b h i : PTm n) :
    Γ ⊢[PRAAx] matEq (iterate T V b h (succ i)) (matMul T (iterate T V b h i) b b h) b h := by
  unfold iterate
  ipra_rw [power_succ] using [subst_matEq,subst_matMul]
  exact matMul_assoc _ _ _ _ _ _ _

theorem power_block (i : PTm n) (alg : Γ ⊢[PRAAx] isRatAlg E a h)
    (ht : Γ ⊢[PRAAx] isBlockAlgMat E a m m h T) :
    Γ ⊢[PRAAx] isBlockAlgMat E a m m h (power T (m*h) i) := by
  ipra_binduct i using [subst_isBlockAlgMat,subst_power]
  · ipra_rw [power_zero] using [subst_isBlockAlgMat]
    exact isBlockAlgMat_id _ _ _ _ alg
  · ipra_step [ih] with [alg,ht] using [subst_isRatAlg,subst_isBlockAlgMat,subst_power]
    ipra_rw [power_succ] using [subst_isBlockAlgMat]
    exact isBlockAlgMat_matMul alg ht ih

theorem iterate_block (i : PTm n) (alg : Γ ⊢[PRAAx] isRatAlg E a h)
    (ht : Γ ⊢[PRAAx] isBlockAlgMat E a m m h T)
    (hv : Γ ⊢[PRAAx] isBlockAlgMat E a m one h V) :
    Γ ⊢[PRAAx] isBlockAlgMat E a m one h (iterate T V (m*h) h i) := by
  have e := isBlockAlgMat_matMul alg (power_block i alg ht) hv
  ipra_rw [one_mul] at e using [subst_isBlockAlgMat,subst_matMul]
  exact e

theorem orbit_block (s : PTm n) (alg : Γ ⊢[PRAAx] isRatAlg E a h)
    (ht : Γ ⊢[PRAAx] isBlockAlgMat E a m m h T)
    (hv : Γ ⊢[PRAAx] isBlockAlgMat E a m one h V) :
    Γ ⊢[PRAAx] isBlockAlgMat E a m s h (orbit T V (m*h) h s) := by
  ipra_binduct s using [subst_isBlockAlgMat,subst_orbit]
  · have z := isBlockAlgMat_zero (Γ := Γ) E a m zero h
    ipra_rw [zero_mul] at z using [subst_isBlockAlgMat,subst_zeroMat]
    ipra_rw [orbit_zero] using [subst_isBlockAlgMat]
    exact z
  · ipra_step [ih] with [alg,ht,hv] using [subst_isRatAlg,subst_isBlockAlgMat,subst_orbit]
    ipra_scope i sh Δ
    have e := hcat_field ih (iterate_block i alg ht hv)
    ipra_rw [one_mul,add_succ,add_zero] at e using [subst_isBlockAlgMat,subst_hcatMat]
    ipra_rw [orbit_succ] using [subst_isBlockAlgMat]
    exact e

#print axioms orbit_zero
#print axioms orbit_succ
#print axioms iterate_zero
#print axioms iterate_succ
#print axioms power_block
#print axioms iterate_block
#print axioms orbit_block

end LeanProofs.IPRA.Analysis.RationalBlockKrylov
