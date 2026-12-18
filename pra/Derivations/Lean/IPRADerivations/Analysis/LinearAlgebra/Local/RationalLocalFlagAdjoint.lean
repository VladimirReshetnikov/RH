import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalSectionAdjoint
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLocalFlagResidual
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalReducingImage

/-! # Projection-free tests for integral operators

For each operator Rᵢ check that im Rᵢ† lies in im E and that a selected
test Tⱼ sends it into im V. Only the invariant subspaces for E, Tⱼ and
their adjoints enter these tests. The projection onto im V is computed
in the conclusion. -/

set_option autoImplicit false
set_option maxHeartbeats 820000
set_option maxRecDepth 15000

namespace LeanProofs.IPRA.Analysis.RationalLocalFlag

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianRationalRowIndependence (transpose subst_transpose)
open RationalCyclicAction (commutes)
open RationalImageProjector (commutes_metric)
open RationalInnerInverse (inImage subst_inImage of_factor)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram subst_metricGram metricProjector metricAdjoint
  subst_metricAdjoint)
open RationalPositiveDefiniteInverse (symmetric_of_matEq_transpose)
open RationalPrimeValuation (nonzero subst_nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant subst_determinant)
open RationalSectionAgreement (constraints residual_of_adjoint subst_residualTest)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p H V E T m k N R J : PTm n}

def reducing (H V T m k : PTm n) :=
  inImage V (matMul T V m m k) m k k ⋏
    inImage V (matMul (metricAdjoint H T m) V m m k) m k k

ipra_subst reducing [subst_inImage,subst_matMul,subst_metricAdjoint]

theorem reducing_commutes
    (sym : Γ ⊢[PRAAx] matEq (transpose H m m) H m m)
    (hn : Γ ⊢[PRAAx] nonzero (determinant H m))
    (nz : Γ ⊢[PRAAx] nonzero (determinant (metricGram H V m k) k))
    (ok : Γ ⊢[PRAAx] reducing H V T m k) :
    Γ ⊢[PRAAx] commutes T (metricProjector H V m k) m :=
  commutes_metric (symmetric_of_matEq_transpose sym) hn nz ok.andE₁ ok.andE₂

def adjointRows (p H V E T m k N R J : PTm n) :=
  reducing H V E m k ⋏
  Fm.all (lt (var 0) (Syn.shift k) ⟶
    let r := Syn.shift m
    let s := Syn.shift k
    let i := entry (Syn.shift J) (var 0)
    let U := entry (Syn.shift R) (var 0)
    let S := entry (Syn.shift T) i
    let D := metricAdjoint (Syn.shift H) U r
    integralRect (Syn.shift p) U r r ⋏ lt i (Syn.shift N) ⋏
      reducing (Syn.shift H) (Syn.shift V) S r s ⋏ inImage (Syn.shift E) D r r r ⋏
      inImage (Syn.shift V) (matMul S D r r r) r s r)

ipra_subst adjointRows [subst_reducing,subst_integralRect,subst_inImage,subst_matMul,
  subst_metricAdjoint,subst_entry,Syn.shift_subst,Syn.subst_shift]

theorem residual_of_ranges
    (sym : Γ ⊢[PRAAx] matEq (transpose H m m) H m m)
    (hn : Γ ⊢[PRAAx] nonzero (determinant H m))
    (nz : Γ ⊢[PRAAx] nonzero (determinant (metricGram H V m k) k))
    (ok : Γ ⊢[PRAAx] adjointRows p H V E T m k N R J) :
    Γ ⊢[PRAAx] residualRows p H V E T m k m m N R J := by
  have e := ok.andE₁
  unfold residualRows
  ipra_enter [hi] with [sym,hn,nz,e] using [subst_matEq,subst_transpose,subst_nonzero,
    subst_determinant,subst_metricGram,subst_reducing,subst_integralRect,subst_entry,subst_residualTest]
  have t := ok.andE₂.allOpen.wk.impE hi
  have u := t.andE₂.andE₂
  have stable := of_factor (matEq_symm (reducing_commutes sym hn nz e))
  have comm := reducing_commutes sym hn nz u.andE₁
  exact .andI t.andE₁ (residual_of_adjoint hn nz t.andE₂.andE₁ stable comm (matEq_refl _ _ _)
    u.andE₂.andE₁ u.andE₂.andE₂)

theorem tests_of_ranges (hp : Γ ⊢[PRAAx] prime p)
    (sym : Γ ⊢[PRAAx] matEq (transpose H m m) H m m)
    (hn : Γ ⊢[PRAAx] nonzero (determinant H m))
    (nz : Γ ⊢[PRAAx] nonzero (determinant (metricGram H V m k) k))
    (ok : Γ ⊢[PRAAx] adjointRows p H V E T m k N R J) :
    Γ ⊢[PRAAx] tests p R (metricProjector H V m k) (constraints H V E T m k m m N) m (N*m) k :=
  tests_of_residual hp sym hn nz (residual_of_ranges sym hn nz ok)

#print axioms reducing_commutes
#print axioms residual_of_ranges
#print axioms tests_of_ranges

end LeanProofs.IPRA.Analysis.RationalLocalFlag
