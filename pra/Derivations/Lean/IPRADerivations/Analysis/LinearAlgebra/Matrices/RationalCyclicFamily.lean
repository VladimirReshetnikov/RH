import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCyclicPrimitive

/-! # Finite families of commuting cyclic actions

A list of matrices has one common period. Multiply the differences
in list order and the corresponding sections in reverse order. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

namespace LeanProofs.IPRA.Analysis.RationalCyclicAction

open_ipra
open RationalMatrixAlgebra
open RationalBlockTriangular
open RationalMatrixTraceAndProjectors (matSub subst_matSub matSub_congr_matEq matSub_self
  matAdd_sub_cancel matMul_sub_left matMul_sub_right)
open RationalLocalExceptional (matMul_add_left matMul_add_right)

variable {n : ℕ} {Γ : List (Fm PTm n)}

open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)

def centralizes (A T m f : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift f) ⟶
    commutes (Syn.shift A) (entry (Syn.shift T) (var 0)) (Syn.shift m))

def commuting (T m f : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift f) ⟶
    centralizes (entry (Syn.shift T) (var 0)) (Syn.shift T) (Syn.shift m) (var 0))

def periodic (T m i f : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift f) ⟶
    matEq (power (entry (Syn.shift T) (var 0)) (Syn.shift m) (Syn.shift i))
      (identityMat (Syn.shift m)) (Syn.shift m) (Syn.shift m))

def joint (T m i f Y k : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift f) ⟶
    killed (entry (Syn.shift T) (var 0)) (Syn.shift m) (Syn.shift i) (Syn.shift Y) (Syn.shift k))

ipra_subst centralizes [Syn.shift_subst,Syn.subst_shift]
ipra_subst commuting [Syn.shift_subst,Syn.subst_shift]
ipra_subst periodic [Syn.shift_subst,Syn.subst_shift]
ipra_subst joint [Syn.shift_subst,Syn.subst_shift]

theorem centralizes_at {A T m f j : PTm n}
    (h : Γ ⊢[PRAAx] centralizes A T m f) (hj : Γ ⊢[PRAAx] lt j f) :
    Γ ⊢[PRAAx] commutes A (entry T j) m := by
  ipra_elim h at j with [hj] using [centralizes,subst_commutes,subst_entry]

theorem commuting_at {T m f j : PTm n}
    (h : Γ ⊢[PRAAx] commuting T m f) (hj : Γ ⊢[PRAAx] lt j f) :
    Γ ⊢[PRAAx] centralizes (entry T j) T m j := by
  ipra_elim h at j with [hj] using [commuting,subst_centralizes,subst_entry]

theorem periodic_at {T m i f j : PTm n}
    (h : Γ ⊢[PRAAx] periodic T m i f) (hj : Γ ⊢[PRAAx] lt j f) :
    Γ ⊢[PRAAx] matEq (power (entry T j) m i) (identityMat m) m m := by
  ipra_elim h at j with [hj] using [periodic,subst_matEq,subst_power,subst_identityMat,subst_entry]

theorem joint_at {T m i f Y k j : PTm n}
    (h : Γ ⊢[PRAAx] joint T m i f Y k) (hj : Γ ⊢[PRAAx] lt j f) :
    Γ ⊢[PRAAx] killed (entry T j) m i Y k := by
  ipra_elim h at j with [hj] using [joint,subst_killed,subst_entry]

private def initial : PTm 1 := identityMat (fstT (var 0))

private def appendDiff : PTm 3 :=
  let m := fstT (var 2)
  matMul (var 1) (difference (entry (sndT (var 2)) (var 0)) m) m m m

private def prependSection : PTm 3 :=
  let m := fstT (var 2)
  let p := sndT (var 2)
  matMul (sectionMap (entry (fstT p) (var 0)) m (sndT p)) (var 1) m m m

def product (T m f : PTm n) := ap2 (rec2 initial appendDiff) f (pairT m T)
def sections (T m i f : PTm n) := ap2 (rec2 initial prependSection) f (pairT m (pairT T i))

ipra_subst product
ipra_subst sections

theorem product_zero (T m : PTm n) : Γ ⊢[PRAAx] product T m zero ≐ identityMat m := by
  ipra_eval [product,initial,subst_identityMat]

theorem product_succ (T m j : PTm n) :
    Γ ⊢[PRAAx] product T m (succ j) ≐ matMul (product T m j) (difference (entry T j) m) m m m := by
  ipra_eval [product,appendDiff,subst_matMul,subst_difference,subst_entry]

theorem sections_zero (T m i : PTm n) : Γ ⊢[PRAAx] sections T m i zero ≐ identityMat m := by
  ipra_eval [sections,initial,subst_identityMat]

theorem sections_succ (T m i j : PTm n) :
    Γ ⊢[PRAAx] sections T m i (succ j) ≐
      matMul (sectionMap (entry T j) m i) (sections T m i j) m m m := by
  ipra_eval [sections,prependSection,subst_matMul,subst_sectionMap,subst_entry]

#print axioms product_succ
#print axioms sections_succ

end LeanProofs.IPRA.Analysis.RationalCyclicAction
