import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLatticeMembership

/-! # Two integral changes of lattice generators

The matrices U and V witness both inclusions. The same witnesses
work after a common linear map, including a singular map. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalCosetCode

open_ipra
open RationalIntegralBlocks (integerRect subst_integerRect)
open RationalMatrixAlgebra (matEq subst_matEq matEq_symm matEq_trans matMul subst_matMul
  matMul_assoc matMul_congr_right matMul_congr_left)
open RationalIntegralAdjugate (weight)

variable {n : ℕ} {Γ : List (Fm PTm n)} {d A B U V W X : PTm n}

def sameLattice (A B d U V : PTm n) :=
  integerRect U d d ⋏ integerRect V d d ⋏
  matEq (matMul A U d d d) B d d ⋏ matEq (matMul B V d d d) A d d

ipra_subst sameLattice [subst_integerRect,subst_matEq,subst_matMul]

theorem sameLattice_symm (h : Γ ⊢[PRAAx] sameLattice A B d U V) :
    Γ ⊢[PRAAx] sameLattice B A d V U := by
  unfold sameLattice at h
  ipra_rcases h as ⟨iu,iv,f,g⟩
  exact .andI iv (.andI iu (.andI g f))

theorem sameLattice_image (G : PTm n) (h : Γ ⊢[PRAAx] sameLattice A B d U V) :
    Γ ⊢[PRAAx] sameLattice (matMul G A d d d) (matMul G B d d d) d U V := by
  unfold sameLattice at h
  ipra_rcases h as ⟨iu,iv,f,g⟩
  exact .andI iu (.andI iv (.andI
    (matEq_trans (matMul_assoc G A U d d d d) (matMul_congr_right G d d d f))
    (matEq_trans (matMul_assoc G B V d d d d) (matMul_congr_right G d d d g))))

theorem sameLattice_right (h : Γ ⊢[PRAAx] sameLattice A B d U V)
    (eq : Γ ⊢[PRAAx] matEq B W d d) :
    Γ ⊢[PRAAx] sameLattice A W d U V := by
  unfold sameLattice at h
  ipra_rcases h as ⟨iu,iv,f,g⟩
  exact .andI iu (.andI iv (.andI (matEq_trans f eq)
    (matEq_trans (matMul_congr_left V d d d (matEq_symm eq)) g)))

theorem sameLattice_mem (ia : Γ ⊢[PRAAx] integerRect A d d) (pa : Γ ⊢[PRAAx] le one (weight A d))
    (ib : Γ ⊢[PRAAx] integerRect B d d) (pb : Γ ⊢[PRAAx] le one (weight B d))
    (hd : Γ ⊢[PRAAx] le one d) (ix : Γ ⊢[PRAAx] integerRect X d one)
    (h : Γ ⊢[PRAAx] sameLattice A B d U V) (mem : Γ ⊢[PRAAx] latticeMem B d X) :
    Γ ⊢[PRAAx] latticeMem A d X := by
  have w := product_of_code_zero ib pb ix mem
  exact latticeMem_image ia pa hd h.andE₁ h.andE₂.andE₂.andE₁ w.andE₁ ix (matEq_symm w.andE₂)

#print axioms subst_sameLattice
#print axioms sameLattice_symm
#print axioms sameLattice_image
#print axioms sameLattice_right
#print axioms sameLattice_mem

end LeanProofs.IPRA.Analysis.RationalCosetCode
