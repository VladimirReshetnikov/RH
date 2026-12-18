import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalHorizontalTests
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalKernelIntersections

/-! # Sections of an image by a family of kernels

For every i, form the intersection of im E, ker B and ker Tᵢ.
The i-th block of a single horizontal concatenation spans precisely
this intersection. Testing a linear functional on the concatenation
is equivalent to testing it on the sections individually. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 17000

namespace LeanProofs.IPRA.Analysis.RationalKernelSections

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open RationalBlockMatrices (vcatMat subst_vcatMat)
open RationalBlockRank (selector stack_zero unstack_zero killsEach horizontal_zero zero_at_block)
open RationalBlockTriangular (zeroMat matMul_zero_left subst_zeroMat)
open RationalInnerInverse (inverse kernel subst_kernel kernel_zero)
open RationalKernelComplement (fixes_kernel)
open RationalMatrixAlgebra
open RationalProjectedEnergy (horizontal horizontal_selector subst_horizontal)

variable {n : ℕ} {Γ : List (Fm PTm n)}
  {E B T L m d k h i r N Y X t : PTm n}

def system (E B T m d k h : PTm n) :=
  vcatMat (matMul B E k m d) (matMul T E h m d) k h d

def block (E B T m d k h : PTm n) :=
  matMul E (kernel (system E B T m d k h) (k+h) d) m d d

ipra_subst system [subst_vcatMat,subst_matMul]
ipra_subst block [subst_matMul,subst_kernel,subst_system]

theorem equations (E B T m d k h : PTm n) :
    let U := block E B T m d k h
    Γ ⊢[PRAAx] matEq (matMul B U k m d) (zeroMat k d) k d ⋏
      matEq (matMul T U h m d) (zeroMat h d) h d := by
  have split := unstack_zero (Γ := Γ) (A := matMul B E k m d) (B := matMul T E h m d)
    (kernel_zero (system E B T m d k h) (k+h) d)
  exact .andI (matEq_trans (matEq_symm (matMul_assoc _ _ _ _ _ _ _)) split.andE₁)
    (matEq_trans (matEq_symm (matMul_assoc _ _ _ _ _ _ _)) split.andE₂)

theorem generates (img : Γ ⊢[PRAAx] matEq (matMul E X m d t) Y m t)
    (b : Γ ⊢[PRAAx] matEq (matMul B Y k m t) (zeroMat k t) k t)
    (a : Γ ⊢[PRAAx] matEq (matMul T Y h m t) (zeroMat h t) h t) :
    Γ ⊢[PRAAx] matEq (matMul (block E B T m d k h) X m d t) Y m t := by
  have z := stack_zero (matEq_trans (matMul_assoc B E X k m d t)
      (matEq_trans (matMul_congr_right B k m t img) b))
    (matEq_trans (matMul_assoc T E X h m d t)
      (matEq_trans (matMul_congr_right T h m t img) a))
  have fix := fixes_kernel (inverse (system E B T m d k h) (k+h) d) z
  exact matEq_trans (matMul_assoc _ _ _ _ _ _ _) (matEq_trans (matMul_congr_right E m d t fix) img)

private def data (E B T m d k h : PTm n) :=
  pairT (pairT E B) (pairT T (pairT (pairT m d) (pairT k h)))

private def body : PTm 2 :=
  let e := fstT (var 1)
  let z := sndT (var 1)
  let x := fstT (sndT z)
  let y := sndT (sndT z)
  block (fstT e) (sndT e) (entry (fstT z) (var 0)) (fstT x) (sndT x) (fstT y) (sndT y)

def sections (E B T m d k h N : PTm n) := horizontal body m d N (data E B T m d k h)

ipra_subst sections [subst_horizontal,data,subst_pairT]

private theorem decode (E B T m d k h i : PTm n) :
    Γ ⊢[PRAAx] inst2 body i (data E B T m d k h) ≐ block E B (entry T i) m d k h := by
  ipra_eval [body,data,subst_block,subst_entry]

theorem select (E B T m d k h : PTm n) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] matEq (matMul (sections E B T m d k h N) (selector N d i) m (N*d) d)
      (block E B (entry T i) m d k h) m d :=
  matEq_congr (.eqRefl _) (decode _ _ _ _ _ _ _ _) (.eqRefl _) (.eqRefl _)
    (horizontal_selector body _ _ _ hi)

def killsBlocks (L E B T r m d k h N : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    let U := block (Syn.shift E) (Syn.shift B) (entry (Syn.shift T) (var 0))
      (Syn.shift m) (Syn.shift d) (Syn.shift k) (Syn.shift h)
    matEq (matMul (Syn.shift L) U (Syn.shift r) (Syn.shift m) (Syn.shift d))
      (zeroMat (Syn.shift r) (Syn.shift d)) (Syn.shift r) (Syn.shift d))

ipra_subst killsBlocks [subst_matEq,subst_matMul,subst_block,subst_entry,subst_zeroMat,
  Syn.shift_subst,Syn.subst_shift]

theorem vanishes (ok : Γ ⊢[PRAAx] killsBlocks L E B T r m d k h N) :
    Γ ⊢[PRAAx] matEq (matMul L (sections E B T m d k h N) r m (N*d))
      (zeroMat r (N*d)) r (N*d) := by
  unfold sections
  apply horizontal_zero
  unfold killsEach
  ipra_enter [hi] using [subst_matEq,subst_matMul,subst_zeroMat,subst_inst2,data,subst_pairT]
  exact matEq_congr (matMul_congr (.eqRefl _) (decode _ _ _ _ _ _ _ _).eqSymm
    (.eqRefl _) (.eqRefl _) (.eqRefl _)) (.eqRefl _) (.eqRefl _) (.eqRefl _) (ok.allOpen.wk.impE hi)

theorem common (E B T m d k h N : PTm n) :
    Γ ⊢[PRAAx] matEq (matMul B (sections E B T m d k h N) k m (N*d))
      (zeroMat k (N*d)) k (N*d) := by
  apply vanishes
  unfold killsBlocks
  ipra_enter [hi] using [subst_matEq,subst_matMul,subst_zeroMat,subst_block,subst_entry]
  exact (equations _ _ _ _ _ _ _).andE₁

theorem on_section
    (ok : Γ ⊢[PRAAx] matEq (matMul L (sections E B T m d k h N) r m (N*d))
      (zeroMat r (N*d)) r (N*d))
    (hi : Γ ⊢[PRAAx] lt i N)
    (img : Γ ⊢[PRAAx] matEq (matMul E X m d t) Y m t)
    (b : Γ ⊢[PRAAx] matEq (matMul B Y k m t) (zeroMat k t) k t)
    (a : Γ ⊢[PRAAx] matEq (matMul (entry T i) Y h m t) (zeroMat h t) h t) :
    Γ ⊢[PRAAx] matEq (matMul L Y r m t) (zeroMat r t) r t := by
  let U := block E B (entry T i) m d k h
  have z : Γ ⊢[PRAAx] matEq (matMul L U r m d) (zeroMat r d) r d :=
    matEq_congr (matMul_congr (.eqRefl _) (decode _ _ _ _ _ _ _ _)
      (.eqRefl _) (.eqRefl _) (.eqRefl _)) (.eqRefl _) (.eqRefl _) (.eqRefl _)
      (zero_at_block ok hi)
  exact matEq_trans (matMul_congr_right L r m t (matEq_symm (generates img b a)))
    (matEq_trans (matEq_symm (matMul_assoc L U X r m d t))
      (matEq_trans (matMul_congr_left X r d t z) (matMul_zero_left _ _ _ _)))

#print axioms generates
#print axioms common
#print axioms vanishes
#print axioms on_section

end LeanProofs.IPRA.Analysis.RationalKernelSections
