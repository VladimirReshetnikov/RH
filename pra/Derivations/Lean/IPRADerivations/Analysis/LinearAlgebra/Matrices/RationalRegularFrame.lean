import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRegularTranslates

/-! # One frame for a regular kernel at all primes

The kernel fixes the selected coordinates, metric and action. Only
the row lattice used to read the basis depends on the prime. -/

set_option autoImplicit false
set_option maxHeartbeats 150000
set_option maxRecDepth 3500

namespace LeanProofs.IPRA.Analysis.RationalProjectedEnergy.Regular

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open Simultaneous (permutation total_pos subst_total)
open RationalIndependentColumns (selectedRank isometries subst_reader)
open RationalLocalClearing (Readout)
open RationalMatrixAlgebra (identityMat subst_identityMat)
open RationalMatrixTraceAndProjectors (metricGram)
open RationalOrthogonalBasis (absorbBasis subst_absorbBasis subst_absorbRank)
open RationalSymmetricFactorization (symmetric positivePivots)

structure Span (n : ℕ) where
  K : PTm 2
  m : PTm n
  k : PTm n
  d : PTm n
  f : PTm n
  z : PTm n
  q : PTm n
  p : PTm n

namespace Span

variable {n : ℕ} {Γ : List (Fm PTm n)} (a : Span n)

def N := Simultaneous.total a.q a.p a.d a.f
def args := Simultaneous.args a.q a.p a.d a.f
def rows := a.m * a.N
def cols := a.k * a.N
def table := kernel a.K a.m a.k a.N a.args a.z
def target := selectedRank (identityMat a.rows) a.table a.rows a.cols
def basis := absorbBasis (identityMat a.rows) zero a.table a.rows zero a.cols
def reader := RationalIndependentColumns.reader (identityMat a.rows) a.table a.rows a.cols a.target
def metric := metricGram (identityMat a.rows) a.basis a.rows a.target

def columnActions := action (permutation true)
def actions := RationalInvariantSubspace.action columnActions
def columnActionCode := data a.m a.N a.args
def actionCode := RationalInvariantSubspace.data a.basis a.reader a.rows a.target a.columnActionCode

def readoutAt (ℓ : PTm n) := Readout.ofRows columnActions ℓ a.basis a.rows a.target a.columnActionCode

def readout : Readout (n+1) :=
  Readout.ofRows columnActions (var 0) (Syn.shift a.basis) (Syn.shift a.rows) (Syn.shift a.target)
    (Syn.shift a.columnActionCode)

theorem laws (hq : Γ ⊢[PRAAx] le two a.q) (hp : Γ ⊢[PRAAx] le two a.p) :
    Γ ⊢[PRAAx] le one a.N ⋏ symmetric a.metric a.target ⋏ positivePivots a.metric a.target ⋏
      isometries actions a.metric a.N a.target a.actionCode ⋏
      leftAction actions (permutation false) (permutation true) a.N a.target a.actionCode a.args :=
  .andI (total_pos a.d a.f hq hp) (span_action a.K a.m a.k a.d a.f a.z hq hp)

theorem checks {ℓ : PTm n} (hq : Γ ⊢[PRAAx] le two a.q) (hp : Γ ⊢[PRAAx] le two a.p)
    (hℓ : Γ ⊢[PRAAx] prime ℓ) :
    Γ ⊢[PRAAx] (a.readoutAt ℓ).checks actions ℓ a.basis a.rows a.target a.N a.actionCode :=
  basis_readout a.K a.m a.k a.d a.f a.z hq hp hℓ

theorem every_prime (hq : Γ ⊢[PRAAx] le two a.q) (hp : Γ ⊢[PRAAx] le two a.p) :
    Γ ⊢[PRAAx] Fm.all (prime (var 0) ⟶ a.readout.checks actions (var 0) (Syn.shift a.basis)
      (Syn.shift a.rows) (Syn.shift a.target) (Syn.shift a.N) (Syn.shift a.actionCode)) := by
  ipra_enter [hℓ] with [hq,hp] using [readout,actionCode,columnActionCode,reader,basis,
    target,table,rows,cols,N,args,selectedRank,subst_absorbBasis,subst_absorbRank,subst_identityMat,subst_kernel,
    subst_reader,subst_total,Simultaneous.subst_args,subst_data,RationalInvariantSubspace.subst_data]
  exact basis_readout a.K (Syn.shift a.m) (Syn.shift a.k) (Syn.shift a.d) (Syn.shift a.f)
    (Syn.shift a.z) hq hp hℓ

#print axioms laws
#print axioms checks
#print axioms every_prime

end Span

end LeanProofs.IPRA.Analysis.RationalProjectedEnergy.Regular
