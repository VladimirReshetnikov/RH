import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLocalFlagAdjoint
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLocalFlagRowSpan
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLocalFlagSupport
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeProjectionSections

/-! # Row-space formulation of the projection price

On each test image, the rows of YᵀH are combinations of the target
rows and the test equations. Each operator needs an integral extension
of its action on V with rows supported on the target and the excluded
columns together. These conditions are equivalent to the section tests.
The local witnesses stay inside iPRA, with no new external parameters. -/

set_option autoImplicit false
set_option maxHeartbeats 1160000
set_option maxRecDepth 20000

namespace LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight.Projection

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalRowIndependence (transpose)
open Primes (prime)
open RationalFullRankSolver (fullColumns)
open RationalKernelSections (coveredRows kills_of_rows rows_of_kills)
open RationalLocalFlag (ambientEigen ambientFlag rowLifts tests_of_rows rows_of_tests
  tests_of_extension supported tests_of_support residualRows extensions_of_residual
  sameAction adjointRows tests_of_ranges)
open RationalMatrixAlgebra
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalTriangularDeterminant (nonzeroDiagonal)

variable {n : ℕ} {Γ : List (Fm PTm n)} {P : Projection n}
  {p E T M A X R J F C L : PTm n} {D : FlagData n}

def testRows (P : Projection n) (E T M : PTm n) :=
  coveredRows (P.constraints P.Y P.k) E (P.constraints P.V P.k) T P.k P.b P.b P.k P.b M

def liftRows (P : Projection n) (p E T M A : PTm n) :=
  rowLifts p P.H P.V (P.constraints (P.excluded E T M) (M*P.b)) P.b P.k (M*P.b) A

theorem liftRows_of_support (hp : Γ ⊢[PRAAx] prime p)
    (sym : Γ ⊢[PRAAx] matEq (transpose P.H P.b P.b) P.H P.b P.b)
    (nz : Γ ⊢[PRAAx] nonzero P.gram)
    (ok : Γ ⊢[PRAAx] supported p P.H P.V E T P.b P.k P.b P.b M A F J X C L) :
    Γ ⊢[PRAAx] P.liftRows p E T M A :=
  rows_of_tests hp nz (target_orthogonal _ _ _ sym) (tests_of_support hp sym nz ok)

theorem liftRows_of_residual (hp : Γ ⊢[PRAAx] prime p)
    (sym : Γ ⊢[PRAAx] matEq (transpose P.H P.b P.b) P.H P.b P.b)
    (hn : Γ ⊢[PRAAx] nonzero (determinant P.H P.b))
    (nz : Γ ⊢[PRAAx] nonzero P.gram)
    (ok : Γ ⊢[PRAAx] residualRows p P.H P.V E T P.b P.k P.b P.b M R J)
    (act : Γ ⊢[PRAAx] sameAction A R P.V P.b P.k) :
    Γ ⊢[PRAAx] P.liftRows p E T M A :=
  rows_of_tests hp nz (target_orthogonal _ _ _ sym) (tests_of_extension hp
    (extensions_of_residual sym hn nz ok act))

theorem liftRows_of_ranges (hp : Γ ⊢[PRAAx] prime p)
    (sym : Γ ⊢[PRAAx] matEq (transpose P.H P.b P.b) P.H P.b P.b)
    (hn : Γ ⊢[PRAAx] nonzero (determinant P.H P.b))
    (nz : Γ ⊢[PRAAx] nonzero P.gram)
    (ok : Γ ⊢[PRAAx] adjointRows p P.H P.V E T P.b P.k M A J) :
    Γ ⊢[PRAAx] P.liftRows p E T M A :=
  rows_of_tests hp nz (target_orthogonal _ _ _ sym) (tests_of_ranges hp sym hn nz ok)

def rowSpanSource (P : Projection n) (p E T M : PTm n) (D : FlagData n) (X : PTm n) :=
  nonzero P.gram ⋏ P.inputs p ⋏ matEq (transpose P.H P.b P.b) P.H P.b P.b ⋏ P.testRows E T M ⋏
    fullColumns D.E P.b P.k ⋏ matEq (matMul P.V X P.b P.k P.k) D.E P.b P.k ⋏
    (ambientEigen D.G D.E D.S P.b P.k ⋎ ambientFlag D.G D.E D.T D.S P.b P.k) ⋏
    nonzeroDiagonal D.S P.k ⋏ P.liftRows p E T M D.G

theorem sections_of_rows (hp : Γ ⊢[PRAAx] prime p) (h : Γ ⊢[PRAAx] P.rowSpanSource p E T M D X) :
    Γ ⊢[PRAAx] P.sectionSource p E T M D X := by
  unfold rowSpanSource at h
  ipra_rcases h as ⟨nz,input,sym,test,indep,span,act,diag,rows⟩
  have images := tests_of_rows hp nz (target_orthogonal E T M sym) rows
  exact .andI nz (.andI input (.andI sym (.andI (kills_of_rows test) (.andI indep
    (.andI span (.andI act (.andI diag images)))))))

theorem rows_of_sections (hp : Γ ⊢[PRAAx] prime p) (h : Γ ⊢[PRAAx] P.sectionSource p E T M D X) :
    Γ ⊢[PRAAx] P.rowSpanSource p E T M D X := by
  unfold sectionSource at h
  ipra_rcases h as ⟨nz,input,sym,test,indep,span,act,diag,images⟩
  have rows := rows_of_tests hp nz (target_orthogonal E T M sym) images
  exact .andI nz (.andI input (.andI sym (.andI (rows_of_kills test) (.andI indep
    (.andI span (.andI act (.andI diag rows)))))))

variable {Δ : List (Fm PTm 1)} {Q : Projection 2} {G : FlagData 2} {U W e Y : PTm 2}
  {N a b l k u c : PTm 1}

def rowSpanTests (Q : Projection 2) (N a b l k u c : PTm 1)
    (U W e : PTm 2) (G : FlagData 2) (Y : PTm 2) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶ prime (var 0) ⟶
    let i := fstT (var 1)
    let x := pairT (var 0) (sndT (var 1))
    let S := Q.atEntry i x
    S.rowSpanSource (var 0) (inst2 U i x) (inst2 W i x) (inst2 e i x) G Y ⋏ totalBound (var 0) S.k G.S
      (Syn.shift a) (Syn.shift b) (Syn.shift l) (Syn.shift k) (Syn.shift u) (Syn.shift c))

theorem sectionTests_of_rows (h : Δ ⊢[PRAAx] Q.rowSpanTests N a b l k u c U W e G Y) :
    Δ ⊢[PRAAx] Q.sectionTests N a b l k u c U W e G Y := by
  unfold sectionTests
  ipra_enter [hi,hp]
  have t := (h.allOpen.wk.wk.impE hi).impE hp
  exact .andI (sections_of_rows hp t.andE₁) t.andE₂

theorem rowSpanTests_of_sections (h : Δ ⊢[PRAAx] Q.sectionTests N a b l k u c U W e G Y) :
    Δ ⊢[PRAAx] Q.rowSpanTests N a b l k u c U W e G Y := by
  unfold rowSpanTests
  ipra_enter [hi,hp]
  have t := (h.allOpen.wk.wk.impE hi).impE hp
  exact .andI (rows_of_sections hp t.andE₁) t.andE₂

#print axioms liftRows_of_support
#print axioms liftRows_of_residual
#print axioms liftRows_of_ranges
#print axioms sectionTests_of_rows
#print axioms rowSpanTests_of_sections

end LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight.Projection
