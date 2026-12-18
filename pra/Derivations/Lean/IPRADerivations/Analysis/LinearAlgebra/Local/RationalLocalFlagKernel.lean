import IPRADerivations.Analysis.LinearAlgebra.Local.RationalKernelInputs
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLocalFlagRestriction
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalKernelIntersections

/-! # Testing projected images on a kernel

One integral basis of the input kernel works at all primes for all
operators. A sufficient test is agreement of Aᵢ P with an integral
operator on that kernel, allowing arbitrary corrections through B. -/

set_option autoImplicit false
set_option maxHeartbeats 820000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.Analysis.RationalLocalFlag

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open RationalBlockTriangular (zeroMat)
open RationalInnerInverse (agrees subst_agrees on_kernel)
open RationalIntegralBlocks (integral_of_integer)
open RationalIntegralSplitting (construct head head_zero coords nullity subst_head subst_nullity
  integral_saturated recover)
open RationalLocalLattice (rowBasisSpan subst_rowBasisSpan)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {p A P B R m b k i : PTm n}

def tests (p A P B m b k : PTm n) :=
  let d := nullity B b m
  ambientImage p A (matMul P (head B b m) m m d) m k d

ipra_subst tests [subst_ambientImage,subst_matMul,subst_head,subst_nullity]

theorem kernel_image (hp : Γ ⊢[PRAAx] prime p) (h : Γ ⊢[PRAAx] tests p A P B m b k) :
    let d := nullity B b m
    let U := rowBasisSpan p (head B b m) m d
    Γ ⊢[PRAAx] ambientImage p A (matMul P U m m d) m k d := by
  dsimp only [ambientImage]
  ipra_enter [hi] with [hp,h] using [subst_prime,subst_tests,subst_matMul,subst_head,
    subst_nullity,subst_rowBasisSpan,subst_entry,subst_integralRect]
  ipra_scope i _ Δ shifting [A,P,B,b,m]
  let d := nullity B' b' m'
  have eq := matMul_assoc (Γ := Δ) (entry A' i) P' (head B' b' m') m' m' m' d
  have prod := integralRect_congr_matEq _ _ _ _ _ hp (wellFormedRect_matMul _ _ _ _ _)
    eq (ambientImage_at h hi)
  exact integralRect_congr_matEq _ _ _ _ _ hp (wellFormedRect_matMul _ _ _ _ _)
    (matEq_symm (matMul_assoc _ _ _ _ _ _ _)) (integral_saturated hp prod)

def extendsOnKernel (p A P B R m b k : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift k) ⟶
    let r := Syn.shift m
    let U := entry (Syn.shift R) (var 0)
    integralRect (Syn.shift p) U r r ⋏
      agrees (matMul (entry (Syn.shift A) (var 0)) (Syn.shift P) r r r) U
        (Syn.shift B) r (Syn.shift b) r)

ipra_subst extendsOnKernel [subst_integralRect,subst_agrees,subst_entry,subst_matMul,
  Syn.shift_subst,Syn.subst_shift]

theorem tests_of_extension (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] extendsOnKernel p A P B R m b k) :
    Γ ⊢[PRAAx] tests p A P B m b k := by
  unfold tests ambientImage
  ipra_enter [hi] with [hp] using [subst_prime,subst_head,subst_nullity,subst_matMul,
    subst_entry,subst_integralRect]
  have t := h.allOpen.wk.impE hi
  have eq := on_kernel t.andE₂ (head_zero _ _ _)
  exact integralRect_congr_matEq _ _ _ _ _ hp (wellFormedRect_matMul _ _ _ _ _)
    (matEq_trans (matEq_symm (matMul_assoc _ _ _ _ _ _ _)) eq)
    (integralRect_matMul _ _ _ _ _ _ hp t.andE₁
      (integral_of_integer hp (construct _ _ _).andE₂.andE₁))

#print axioms kernel_image
#print axioms tests_of_extension

end LeanProofs.IPRA.Analysis.RationalLocalFlag
