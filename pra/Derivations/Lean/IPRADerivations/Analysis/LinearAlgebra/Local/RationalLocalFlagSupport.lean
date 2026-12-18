import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalSectionExtension
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLocalFlagKernel

/-! # Testing projected operators through integral extensions

For each Aᵢ, use an integral row matrix built from the target V and a
single test section. Only its action on V needs to match Aᵢ. The two
summands that make up this matrix may have denominators. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 15800

namespace LeanProofs.IPRA.Analysis.RationalLocalFlag

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianRationalRowIndependence (transpose subst_transpose)
open RationalBlockTriangular (zeroMat subst_zeroMat)
open RationalInnerInverse (on_kernel)
open RationalIntegralBlocks (integral_of_integer)
open RationalIntegralSplitting (construct head head_zero nullity subst_head subst_nullity)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram subst_metricGram metricProjector subst_metricProjector)
open RationalPrimeValuation (nonzero subst_nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant subst_determinant)
open RationalSectionAgreement (constraints subst_constraints mixedRows subst_mixedRows extension)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p H V E T m k d h N A F J X C L i : PTm n}

def supportedAt (p H V E T m k d h N A i X C L : PTm n) :=
  let W := matMul E X m d m
  let R := mixedRows H V C W m k m
  let S := entry T i
  lt i N ⋏ matEq (matMul S W h m m) (zeroMat h m) h m ⋏
    matEq (matMul S (metricProjector H V m k) h m m) (matMul L S h h m) h m ⋏
    integralRect p R m m ⋏ matEq (matMul A V m m k) (matMul R V m m k) m k

ipra_subst supportedAt [subst_matMul,subst_mixedRows,subst_entry,subst_matEq,subst_zeroMat,
  subst_metricProjector,subst_integralRect]

theorem test_of_support (hp : Γ ⊢[PRAAx] prime p)
    (sym : Γ ⊢[PRAAx] matEq (transpose H m m) H m m)
    (nz : Γ ⊢[PRAAx] nonzero (determinant (metricGram H V m k) k))
    (stable : Γ ⊢[PRAAx] matEq (matMul (metricProjector H V m k) E m m d) (matMul E F m d d) m d)
    (ok : Γ ⊢[PRAAx] supportedAt p H V E T m k d h N A i X C L) :
    let B := constraints H V E T m k d h N
    let t := nullity B (N*d) m
    Γ ⊢[PRAAx] integralRect p (matMul A
      (matMul (metricProjector H V m k) (head B (N*d) m) m m t) m m t) m t := by
  let W := matMul E X m d m
  let R := mixedRows H V C W m k m
  have e := ok.andE₂.andE₂
  have ext := extension sym nz ok.andE₁ (matEq_refl W m m) ok.andE₂.andE₁ stable
    e.andE₁ (matEq_refl R m m) e.andE₂.andE₂
  have eq := on_kernel ext (head_zero _ _ _)
  exact integralRect_congr_matEq _ _ _ _ _ hp (wellFormedRect_matMul _ _ _ _ _)
    (matEq_trans (matEq_symm (matMul_assoc _ _ _ _ _ _ _)) eq)
    (integralRect_matMul _ _ _ _ _ _ hp e.andE₂.andE₁
      (integral_of_integer hp (construct _ _ _).andE₂.andE₁))

def supported (p H V E T m k d h N A F J X C L : PTm n) :=
  matEq (matMul (metricProjector H V m k) E m m d) (matMul E F m d d) m d ⋏
  Fm.all (lt (var 0) (Syn.shift k) ⟶
    let atRow := fun Z => entry (Syn.shift Z) (var 0)
    supportedAt (Syn.shift p) (Syn.shift H) (Syn.shift V) (Syn.shift E) (Syn.shift T)
      (Syn.shift m) (Syn.shift k) (Syn.shift d) (Syn.shift h) (Syn.shift N)
      (atRow A) (atRow J) (atRow X) (atRow C) (atRow L))

ipra_subst supported [subst_matEq,subst_metricProjector,subst_matMul,subst_supportedAt,subst_entry,
  Syn.shift_subst,Syn.subst_shift]

theorem tests_of_support (hp : Γ ⊢[PRAAx] prime p)
    (sym : Γ ⊢[PRAAx] matEq (transpose H m m) H m m)
    (nz : Γ ⊢[PRAAx] nonzero (determinant (metricGram H V m k) k))
    (ok : Γ ⊢[PRAAx] supported p H V E T m k d h N A F J X C L) :
    Γ ⊢[PRAAx] tests p A (metricProjector H V m k) (constraints H V E T m k d h N) m (N*d) k := by
  have stable := ok.andE₁
  unfold tests ambientImage
  ipra_enter [hi] with [hp,sym,nz,stable] using [subst_prime,subst_matEq,subst_transpose,
    subst_nonzero,subst_determinant,subst_metricGram,subst_matMul,subst_metricProjector,
    subst_integralRect,subst_entry,subst_constraints,subst_head,subst_nullity]
  exact test_of_support hp sym nz stable (ok.andE₂.allOpen.wk.impE hi)

#print axioms test_of_support
#print axioms tests_of_support

end LeanProofs.IPRA.Analysis.RationalLocalFlag
