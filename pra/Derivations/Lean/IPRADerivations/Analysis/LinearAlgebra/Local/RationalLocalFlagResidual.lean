import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalSectionResidual
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLocalFlagKernel

/-! # Testing an integral family by the residuals of its adjoint columns

The sequence J chooses one test for each operator. There is no need
to supply row decompositions, intertwiners or an integral basis for
the source. An alternative integral family R can also be used if it
agrees with A on V. -/

set_option autoImplicit false
set_option maxHeartbeats 810000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.Analysis.RationalLocalFlag

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianRationalRowIndependence (transpose subst_transpose)
open RationalInnerInverse (subst_agrees)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram subst_metricGram metricProjector subst_metricProjector)
open RationalPrimeValuation (nonzero subst_nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant subst_determinant)
open RationalSectionAgreement (constraints subst_constraints residualTest subst_residualTest
  residual_extension)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p H V E T m k d h N A R J : PTm n}

def residualRows (p H V E T m k d h N R J : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift k) ⟶
    let U := entry (Syn.shift R) (var 0)
    let r := Syn.shift m
    integralRect (Syn.shift p) U r r ⋏
      residualTest (Syn.shift H) (Syn.shift V) (Syn.shift E) (Syn.shift T)
        r (Syn.shift k) (Syn.shift d) (Syn.shift h) (Syn.shift N) U r (entry (Syn.shift J) (var 0)))

ipra_subst residualRows [subst_integralRect,subst_residualTest,subst_entry,
  Syn.shift_subst,Syn.subst_shift]

def sameAction (A R V m k : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift k) ⟶
    let act := fun U => matMul (entry (Syn.shift U) (var 0)) (Syn.shift V) (Syn.shift m)
      (Syn.shift m) (Syn.shift k)
    matEq (act A) (act R) (Syn.shift m) (Syn.shift k))

ipra_subst sameAction [subst_matEq,subst_matMul,subst_entry,Syn.shift_subst,Syn.subst_shift]

theorem extensions_of_residual
    (sym : Γ ⊢[PRAAx] matEq (transpose H m m) H m m)
    (hn : Γ ⊢[PRAAx] nonzero (determinant H m))
    (nz : Γ ⊢[PRAAx] nonzero (determinant (metricGram H V m k) k))
    (ok : Γ ⊢[PRAAx] residualRows p H V E T m k d h N R J)
    (act : Γ ⊢[PRAAx] sameAction A R V m k) :
    Γ ⊢[PRAAx] extendsOnKernel p A (metricProjector H V m k) (constraints H V E T m k d h N)
      R m (N*d) k := by
  unfold extendsOnKernel
  ipra_enter [hi] with [sym,hn,nz] using [subst_matEq,subst_transpose,subst_nonzero,
    subst_determinant,subst_metricGram,subst_integralRect,subst_entry,subst_agrees,
    subst_constraints,subst_matMul,subst_metricProjector]
  have t := ok.allOpen.wk.impE hi
  exact .andI t.andE₁ (residual_extension sym hn nz t.andE₂ (act.allOpen.wk.impE hi))

theorem tests_of_residual (hp : Γ ⊢[PRAAx] prime p)
    (sym : Γ ⊢[PRAAx] matEq (transpose H m m) H m m)
    (hn : Γ ⊢[PRAAx] nonzero (determinant H m))
    (nz : Γ ⊢[PRAAx] nonzero (determinant (metricGram H V m k) k))
    (ok : Γ ⊢[PRAAx] residualRows p H V E T m k d h N A J) :
    Γ ⊢[PRAAx] tests p A (metricProjector H V m k) (constraints H V E T m k d h N) m (N*d) k := by
  apply tests_of_extension hp (extensions_of_residual sym hn nz ok ?_)
  unfold sameAction
  ipra_enter [hi]
  exact matEq_refl _ _ _

#print axioms extensions_of_residual
#print axioms tests_of_residual

end LeanProofs.IPRA.Analysis.RationalLocalFlag
