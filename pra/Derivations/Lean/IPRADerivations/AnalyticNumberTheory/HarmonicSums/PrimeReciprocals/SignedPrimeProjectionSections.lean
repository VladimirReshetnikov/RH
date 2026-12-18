import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalKernelSections
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLocalJacobiRetraction
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeProjectionKernel

/-! # Exclude sections of a fixed image orthogonal to the target

For each test Tᵢ the excluded columns span im E ∩ ker Tᵢ ∩ ker(VᵀH).
The target is therefore admissible. The right test Y need only be
checked against each section separately. -/

set_option autoImplicit false
set_option maxHeartbeats 920000
set_option maxRecDepth 16500

namespace LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight.Projection

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open GaussianRationalRowIndependence (transpose subst_transpose)
open Primes (prime)
open RationalBlockTriangular (zeroMat)
open RationalFullRankSolver (fullColumns)
open RationalKernelSections (sections subst_sections killsBlocks common vanishes on_section)
open RationalLocalFlag (ambientEigen ambientFlag)
open RationalLocalJacobiRetraction (orthogonal_symm)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricProjector)
open RationalPrimeValuation (nonzero)
open RationalTriangularDeterminant (nonzeroDiagonal)

variable {n : ℕ} {Γ : List (Fm PTm n)} {P : Projection n} {p E T M i Z W d X : PTm n}
  {D : FlagData n}

def excluded (P : Projection n) (E T M : PTm n) :=
  sections E (P.constraints P.V P.k) T P.b P.b P.k P.b M

def testsEach (P : Projection n) (E T M : PTm n) :=
  killsBlocks (P.constraints P.Y P.k) E (P.constraints P.V P.k) T P.k P.b P.b P.k P.b M

theorem target_orthogonal (E T M : PTm n) (sym : Γ ⊢[PRAAx] matEq (transpose P.H P.b P.b) P.H P.b P.b) :
    Γ ⊢[PRAAx] P.orthogonal (P.excluded E T M) (M*P.b) P.V :=
  orthogonal_symm _ _ _ _ _ _ sym (common _ _ _ _ _ _ _ _)

theorem test_orthogonal (sym : Γ ⊢[PRAAx] matEq (transpose P.H P.b P.b) P.H P.b P.b)
    (test : Γ ⊢[PRAAx] P.testsEach E T M) :
    Γ ⊢[PRAAx] P.orthogonal (P.excluded E T M) (M*P.b) P.Y :=
  orthogonal_symm _ _ _ _ _ _ sym (vanishes test)

theorem tests_on_image (test : Γ ⊢[PRAAx] P.testsEach E T M) (hi : Γ ⊢[PRAAx] lt i M)
    (img : Γ ⊢[PRAAx] matEq (matMul E W P.b P.b d) Z P.b d)
    (orth : Γ ⊢[PRAAx] matEq (matMul (P.constraints P.V P.k) Z P.k P.b d)
      (zeroMat P.k d) P.k d)
    (ker : Γ ⊢[PRAAx] matEq (matMul (entry T i) Z P.b P.b d) (zeroMat P.b d) P.b d) :
    Γ ⊢[PRAAx] matEq (matMul (P.constraints P.Y P.k) Z P.k P.b d) (zeroMat P.k d) P.k d :=
  on_section (vanishes test) hi img orth ker

def sectionSource (P : Projection n) (p E T M : PTm n) (D : FlagData n) (X : PTm n) :=
  nonzero P.gram ⋏ P.inputs p ⋏ matEq (transpose P.H P.b P.b) P.H P.b P.b ⋏ P.testsEach E T M ⋏
    fullColumns D.E P.b P.k ⋏ matEq (matMul P.V X P.b P.k P.k) D.E P.b P.k ⋏
    (ambientEigen D.G D.E D.S P.b P.k ⋎ ambientFlag D.G D.E D.T D.S P.b P.k) ⋏
    nonzeroDiagonal D.S P.k ⋏ RationalLocalFlag.tests p D.G (metricProjector P.H P.V P.b P.k)
      (P.constraints (P.excluded E T M) (M*P.b)) P.b (M*P.b) P.k

theorem kernel_of_sections (h : Γ ⊢[PRAAx] P.sectionSource p E T M D X) :
    Γ ⊢[PRAAx] P.kernelSource p (P.excluded E T M) (M*P.b) D X := by
  have a := h.andE₂.andE₂
  exact .andI h.andE₁ (.andI h.andE₂.andE₁ (.andI (test_orthogonal a.andE₁ a.andE₂.andE₁)
    (.andI (target_orthogonal _ _ _ a.andE₁) a.andE₂.andE₂)))

theorem excluded_at (Q : Projection 2) (A B N : PTm 2) (i x : PTm n) :
    inst2 (Q.excluded A B N) i x = (Q.atEntry i x).excluded (inst2 A i x) (inst2 B i x) (inst2 N i x) := by
  simp only [excluded,constraints,atEntry,inst2,subst_sections,subst_matMul,subst_transpose]

variable {Δ : List (Fm PTm 1)} {Q : Projection 2} {F : FlagData 2} {U J e Y : PTm 2}
  {N A B L k u c : PTm 1}

def sectionTests (Q : Projection 2) (N A B L k u c : PTm 1)
    (U J e : PTm 2) (F : FlagData 2) (Y : PTm 2) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶ prime (var 0) ⟶
    let i := fstT (var 1)
    let x := pairT (var 0) (sndT (var 1))
    let R := Q.atEntry i x
    R.sectionSource (var 0) (inst2 U i x) (inst2 J i x) (inst2 e i x) F Y ⋏ totalBound (var 0) R.k F.S
      (Syn.shift A) (Syn.shift B) (Syn.shift L) (Syn.shift k) (Syn.shift u) (Syn.shift c))

theorem kernelFlags_of_sections (h : Δ ⊢[PRAAx] Q.sectionTests N A B L k u c U J e F Y) :
    Δ ⊢[PRAAx] Q.kernelFlags N A B L k u c (Q.excluded U J e) (e*Q.b) F Y := by
  unfold kernelFlags
  ipra_enter [hi,hp]
  have t := (h.allOpen.wk.wk.impE hi).impE hp
  have width (i x : PTm 2) : inst2 (e*Q.b) i x = inst2 e i x * (Q.atEntry i x).b := by
    simp only [inst2,atEntry,PTm.subst_mul]
  rw [excluded_at,width]
  exact .andI (kernel_of_sections t.andE₁) t.andE₂

#print axioms target_orthogonal
#print axioms test_orthogonal
#print axioms tests_on_image
#print axioms kernelFlags_of_sections

end LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight.Projection
