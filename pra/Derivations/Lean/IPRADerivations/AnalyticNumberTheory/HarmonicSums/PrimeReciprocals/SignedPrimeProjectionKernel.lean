import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLocalFlagKernel
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeProjectionTotal

/-! # Projections on inputs cut out by orthogonality equations

Use a single integral basis of the kernel of RᵀH. Orthogonality of
the right test and the target supplies both required coordinate
maps. There is no independence assumption on the excluded columns R,
and neither the basis nor its coordinates depend on a local prime. -/

set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option maxRecDepth 19000

namespace LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight.Projection

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalRowIndependence (transpose subst_transpose)
open Primes (prime)
open RationalBlockTriangular (zeroMat)
open RationalFullRankSolver (fullColumns)
open RationalIntegralSplitting (head coords nullity construct recover head_full
  subst_head subst_coords subst_nullity)
open RationalLocalFlag (ambientEigen ambientFlag kernel_image)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricProjector)
open RationalPrimeValuation (nonzero)
open RationalTriangularDeterminant (nonzeroDiagonal)

variable {n : ℕ} {Γ : List (Fm PTm n)} {P : Projection n} {p X R a : PTm n} {D : FlagData n}

def constraints (P : Projection n) (R a : PTm n) :=
  matMul (transpose R P.b a) P.H a P.b P.b

def orthogonalInputs (P : Projection n) (R a : PTm n) : Projection n :=
  let L := P.constraints R a
  let d := nullity L a P.b
  {P with d, F := head L a P.b, B := matMul (coords L a P.b) P.Y d P.b P.k}

def sectionData (P : Projection n) (R a : PTm n) (D : FlagData n) : FlagData n :=
  let L := P.constraints R a
  {D with W := matMul (coords L a P.b) P.V (nullity L a P.b) P.b P.k}

def orthogonal (P : Projection n) (R a Y : PTm n) :=
  matEq (matMul (P.constraints R a) Y a P.b P.k) (zeroMat a P.k) a P.k

def kernelSource (P : Projection n) (p R a : PTm n) (D : FlagData n) (X : PTm n) :=
  nonzero P.gram ⋏ P.inputs p ⋏ P.orthogonal R a P.Y ⋏ P.orthogonal R a P.V ⋏
    fullColumns D.E P.b P.k ⋏ matEq (matMul P.V X P.b P.k P.k) D.E P.b P.k ⋏
    (ambientEigen D.G D.E D.S P.b P.k ⋎ ambientFlag D.G D.E D.T D.S P.b P.k) ⋏
    nonzeroDiagonal D.S P.k ⋏
    RationalLocalFlag.tests p D.G (metricProjector P.H P.V P.b P.k) (P.constraints R a) P.b a P.k

theorem setup_of_kernel (h : Γ ⊢[PRAAx] P.kernelSource p R a D X) :
    Γ ⊢[PRAAx] (P.orthogonalInputs R a).setup p := by
  let L := P.constraints R a
  exact .andI h.andE₁ (.andI (head_full L a P.b) (.andI
    (recover (construct L a P.b) h.andE₂.andE₂.andE₁) h.andE₂.andE₁))

theorem ambient_of_kernel (hp : Γ ⊢[PRAAx] prime p) (h : Γ ⊢[PRAAx] P.kernelSource p R a D X) :
    Γ ⊢[PRAAx] (P.orthogonalInputs R a).ambientSource p (P.sectionData R a D) X := by
  unfold kernelSource at h
  ipra_rcases h as ⟨_,_,_,hv,rank,span,act,reg,img⟩
  have sec := recover (construct (P.constraints R a) a P.b) hv
  exact .andI rank (.andI span (.andI act (.andI reg (.andI (kernel_image hp img) (.orI₂ sec)))))

theorem orthogonalInputs_at (Q : Projection 2) (U b : PTm 2) (i x : PTm n) :
    (Q.orthogonalInputs U b).atEntry i x =
      (Q.atEntry i x).orthogonalInputs (inst2 U i x) (inst2 b i x) := by
  simp only [orthogonalInputs,atEntry,constraints,inst2,subst_nullity,subst_head,
    subst_coords,subst_matMul,subst_transpose]

variable {Δ : List (Fm PTm 1)} {Q : Projection 2} {F : FlagData 2} {U b Y : PTm 2}
  {N A B L k u c : PTm 1}

def sectionFlags (Q : Projection 2) (U b : PTm 2) (F : FlagData 2) : FlagData 2 :=
  let i := fstT (var 1)
  let x := pairT (var 0) (sndT (var 1))
  (Q.atEntry i x).sectionData (inst2 U i x) (inst2 b i x) F

def kernelFlags (Q : Projection 2) (N A B L k u c : PTm 1)
    (U b : PTm 2) (F : FlagData 2) (Y : PTm 2) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶ prime (var 0) ⟶
    let i := fstT (var 1)
    let x := pairT (var 0) (sndT (var 1))
    let T := Q.atEntry i x
    T.kernelSource (var 0) (inst2 U i x) (inst2 b i x) F Y ⋏ totalBound (var 0) T.k F.S
      (Syn.shift A) (Syn.shift B) (Syn.shift L) (Syn.shift k) (Syn.shift u) (Syn.shift c))

theorem total_of_kernel (h : Δ ⊢[PRAAx] Q.kernelFlags N A B L k u c U b F Y) :
    Δ ⊢[PRAAx] (Q.orthogonalInputs U b).totalFlags N A B L k u c (Q.sectionFlags U b F) Y := by
  unfold totalFlags
  ipra_enter [hn,hp]
  rw [orthogonalInputs_at]
  have t := (h.allOpen.wk.wk.impE hn).impE hp
  exact .andI (setup_of_kernel t.andE₁) (.andI (ambient_of_kernel hp t.andE₁) t.andE₂)

#print axioms setup_of_kernel
#print axioms ambient_of_kernel
#print axioms total_of_kernel

end LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight.Projection
