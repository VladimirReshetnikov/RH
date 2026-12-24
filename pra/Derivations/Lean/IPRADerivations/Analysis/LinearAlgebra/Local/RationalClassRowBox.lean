import IPRADerivations.Foundations.GradedBoxPrefix
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalClassRow

/-! # A single address for a row from any class, ordered by size

At fixed cutoff v a prefix through size t uses the same word bound
as the whole box. A row with size s lies in the block numbered s−1. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations

variable {n : ℕ}

def rawLimit (e d D v t : PTm n) := GradedBox.limit (classLimit d D) (wordLimit e d D v) t
def rawSize (e d D v z : PTm n) := GradedBox.grade (classLimit d D) (wordLimit e d D v) z
def rawClass (e d D v z : PTm n) := GradedBox.addr (classLimit d D) (wordLimit e d D v) z
def rawWord (e d D v z : PTm n) := GradedBox.word (classLimit d D) (wordLimit e d D v) z

def rowPosition (E e d D v i k : PTm n) :=
  GradedBox.pack (classLimit d D) (wordLimit e d D v) (classSize E e d D v i k) i k

ipra_subst rawLimit [GradedBox.subst_limit,subst_classLimit,subst_wordLimit]
ipra_subst rawSize [GradedBox.subst_grade,subst_classLimit,subst_wordLimit]
ipra_subst rawClass [GradedBox.subst_addr,subst_classLimit,subst_wordLimit]
ipra_subst rawWord [GradedBox.subst_word,subst_classLimit,subst_wordLimit]
ipra_subst rowPosition [GradedBox.subst_pack,subst_classLimit,subst_wordLimit,subst_classSize]

variable {Γ : List (Fm PTm 1)} {E e d D v t i k z : PTm 1}

theorem row_position (ord : Γ ⊢[PRAAx] orderData E e d D)
    (h : Γ ⊢[PRAAx] classRow E e d D v i k ≐ one) :
    let z := rowPosition E e d D v i k
    Γ ⊢[PRAAx] lt z (rawLimit e d D v v) ⋏ (rawSize e d D v z ≐ classSize E e d D v i k) ⋏
      (rawClass e d D v z ≐ i) ⋏ (rawWord e d D v z ≐ k) := by
  ipra_rcases classRow_bounds ord h as ⟨hi,hk,lo,up⟩
  exact .andI (GradedBox.pack_lt lo up hi hk) (GradedBox.unpack_pack lo hi hk)

theorem row_prefix (ord : Γ ⊢[PRAAx] orderData E e d D)
    (h : Γ ⊢[PRAAx] classRow E e d D v i k ≐ one)
    (small : Γ ⊢[PRAAx] le (classSize E e d D v i k) t) :
    Γ ⊢[PRAAx] lt (rowPosition E e d D v i k) (rawLimit e d D v t) := by
  ipra_rcases classRow_bounds ord h as ⟨hi,hk,lo,_⟩
  exact GradedBox.pack_lt lo small hi hk

#print axioms subst_rawLimit
#print axioms subst_rawSize
#print axioms subst_rawClass
#print axioms subst_rawWord
#print axioms subst_rowPosition
#print axioms row_position
#print axioms row_prefix

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
