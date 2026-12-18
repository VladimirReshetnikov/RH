import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalProjectedRows
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLocalFlagKernel

/-! # Integral row extensions are equivalent to projected integrality

For each Aᵢ, ask for an integral matrix R agreeing with Aᵢ on V whose
rows lie in the span of VᵀH and B. The witnesses are internal to iPRA
and may vary with i. Conversely, one recovers R by composing the given
integral image with the integral coordinate map on ker B. -/

set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 17500

namespace LeanProofs.IPRA.Analysis.RationalLocalFlag

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open RationalBlockTriangular (zeroMat subst_zeroMat)
open RationalInnerInverse (agrees on_kernel kernel_zero)
open RationalIntegralBlocks (integral_of_integer)
open RationalIntegralSplitting (head coords nullity construct recover head_zero subst_head subst_nullity)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram subst_metricGram metricProjector subst_metricProjector
  metricProjector_mul_V)
open RationalPrimeValuation (nonzero subst_nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant subst_determinant)
open RationalSectionAgreement (rowSupport subst_rowSupport extension_of_rows rows_of_extension)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p H V B m k b A R : PTm n}

def rowLift (p H V B m k b A : PTm n) :=
  Fm.ex (let U := var 0
    let t := Syn.shift m
    let s := Syn.shift k
    let W := Syn.shift V
    integralRect (Syn.shift p) U t t ⋏
      matEq (matMul (Syn.shift A) W t t s) (matMul U W t t s) t s ⋏
      rowSupport (Syn.shift H) W (Syn.shift B) U t s (Syn.shift b) t)

ipra_subst rowLift [subst_integralRect,subst_matEq,subst_matMul,subst_rowSupport,
  Syn.shift_subst,Syn.subst_shift]

theorem rowLift_of_witness (int : Γ ⊢[PRAAx] integralRect p R m m)
    (act : Γ ⊢[PRAAx] matEq (matMul A V m m k) (matMul R V m m k) m k)
    (rows : Γ ⊢[PRAAx] rowSupport H V B R m k b m) :
    Γ ⊢[PRAAx] rowLift p H V B m k b A := by
  refine .exI R ?_
  simpa only [Fm.subst_and,subst_integralRect,subst_matEq,subst_matMul,subst_rowSupport,
    Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift] using Prf.andI int (Prf.andI act rows)

theorem rowLift_of_agreement
    (nz : Γ ⊢[PRAAx] nonzero (determinant (metricGram H V m k) k))
    (bv : Γ ⊢[PRAAx] matEq (matMul B V b m k) (zeroMat b k) b k)
    (int : Γ ⊢[PRAAx] integralRect p R m m)
    (eq : Γ ⊢[PRAAx] agrees (matMul A (metricProjector H V m k) m m m) R B m b m) :
    Γ ⊢[PRAAx] rowLift p H V B m k b A := by
  have fixed := matEq_trans (matMul_assoc A _ V m m m k)
    (matMul_congr_right A m m k (metricProjector_mul_V _ _ _ _ nz))
  exact rowLift_of_witness int (matEq_trans (matEq_symm fixed) (on_kernel eq bv)) (rows_of_extension eq)

theorem image_of_rowLift (hp : Γ ⊢[PRAAx] prime p)
    (nz : Γ ⊢[PRAAx] nonzero (determinant (metricGram H V m k) k))
    (bv : Γ ⊢[PRAAx] matEq (matMul B V b m k) (zeroMat b k) b k)
    (ok : Γ ⊢[PRAAx] rowLift p H V B m k b A) :
    let t := nullity B b m
    Γ ⊢[PRAAx] integralRect p (matMul A (matMul (metricProjector H V m k)
      (head B b m) m m t) m m t) m t := by
  dsimp only
  unfold rowLift at ok
  ipra_obtain ⟨int,act,rows⟩ := ok with [hp,nz,bv] using [subst_prime,subst_nonzero,
    subst_determinant,subst_metricGram,subst_matEq,subst_zeroMat,subst_matMul,subst_integralRect,
    subst_metricProjector,subst_head,subst_nullity]
  have eq := on_kernel (extension_of_rows nz bv act rows) (head_zero _ _ _)
  exact integralRect_congr_matEq _ _ _ _ _ hp (wellFormedRect_matMul _ _ _ _ _)
    (matEq_trans (matEq_symm (matMul_assoc _ _ _ _ _ _ _)) eq)
    (integralRect_matMul _ _ _ _ _ _ hp int (integral_of_integer hp (construct _ _ _).andE₂.andE₁))

theorem rowLift_of_image (hp : Γ ⊢[PRAAx] prime p)
    (nz : Γ ⊢[PRAAx] nonzero (determinant (metricGram H V m k) k))
    (bv : Γ ⊢[PRAAx] matEq (matMul B V b m k) (zeroMat b k) b k)
    (img : Γ ⊢[PRAAx] integralRect p (matMul A (matMul (metricProjector H V m k)
      (head B b m) m m (nullity B b m)) m m (nullity B b m)) m (nullity B b m)) :
    Γ ⊢[PRAAx] rowLift p H V B m k b A := by
  let F := head B b m
  let C := coords B b m
  let d := nullity B b m
  let P := metricProjector H V m k
  let U := matMul A P m m m
  have split := construct (Γ := Γ) B b m
  have int := integralRect_congr_matEq _ _ _ _ _ hp (wellFormedRect_matMul _ _ _ _ _)
    (matMul_assoc A P F m m m d) img
  refine rowLift_of_agreement nz bv (integralRect_matMul _ _ _ _ _ _ hp int
    (integral_of_integer hp split.andE₂.andE₂.andE₂.andE₁)) ?_
  have fix := recover split (kernel_zero B b m)
  exact matEq_symm (matEq_trans (matMul_assoc _ C _ m d m m)
    (matEq_trans (matMul_assoc U F _ m m d m) (matMul_congr_right U m m m fix)))

def rowLifts (p H V B m k b A : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift k) ⟶ rowLift (Syn.shift p) (Syn.shift H) (Syn.shift V)
    (Syn.shift B) (Syn.shift m) (Syn.shift k) (Syn.shift b) (entry (Syn.shift A) (var 0)))

ipra_subst rowLifts [subst_rowLift,subst_entry,Syn.shift_subst,Syn.subst_shift]

theorem tests_of_rows (hp : Γ ⊢[PRAAx] prime p)
    (nz : Γ ⊢[PRAAx] nonzero (determinant (metricGram H V m k) k))
    (bv : Γ ⊢[PRAAx] matEq (matMul B V b m k) (zeroMat b k) b k)
    (ok : Γ ⊢[PRAAx] rowLifts p H V B m k b A) :
    Γ ⊢[PRAAx] tests p A (metricProjector H V m k) B m b k := by
  unfold tests ambientImage
  ipra_enter [hi] with [hp,nz,bv] using [subst_prime,subst_nonzero,subst_determinant,subst_metricGram,
    subst_matEq,subst_zeroMat,subst_matMul,subst_integralRect,subst_metricProjector,subst_head,
    subst_nullity,subst_entry]
  exact image_of_rowLift hp nz bv (ok.allOpen.wk.impE hi)

theorem rows_of_tests (hp : Γ ⊢[PRAAx] prime p)
    (nz : Γ ⊢[PRAAx] nonzero (determinant (metricGram H V m k) k))
    (bv : Γ ⊢[PRAAx] matEq (matMul B V b m k) (zeroMat b k) b k)
    (ok : Γ ⊢[PRAAx] tests p A (metricProjector H V m k) B m b k) :
    Γ ⊢[PRAAx] rowLifts p H V B m k b A := by
  unfold rowLifts
  ipra_enter [hi] with [hp,nz,bv] using [subst_prime,subst_nonzero,subst_determinant,subst_metricGram,
    subst_matEq,subst_zeroMat,subst_matMul,subst_rowLift,subst_entry]
  refine rowLift_of_image hp nz bv ?_
  simpa only [Syn.shift,subst_matMul,subst_metricProjector,subst_head,subst_nullity] using
    ok.allOpen.wk.impE hi

#print axioms rowLift_of_image
#print axioms image_of_rowLift
#print axioms tests_of_rows
#print axioms rows_of_tests

end LeanProofs.IPRA.Analysis.RationalLocalFlag
