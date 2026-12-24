import IPRADerivations.Analysis.LinearAlgebra.Local.RationalTableProductImage

/-! # Cutoff and preimage laws of the multiplication program

An unused input has the cutoff size, and every kernel has positive
degree. Thus overflow always entails the lower bound needed by the
sieve. Every occupied row passing the test has a real preimage. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra

variable {Γ : List (Fm PTm 1)} {E e d D A T S R m H I J L v C r s : PTm 1}

theorem product_cut (ord : Γ ⊢[PRAAx] orderData E e d D)
    (a : Γ ⊢[PRAAx] fullIdeal E A d)
    (pair : Γ ⊢[PRAAx] kernelPair E e d T S R m H I J L)
    (cap : Γ ⊢[PRAAx] le (tableFactor e d D) C)
    (out : Γ ⊢[PRAAx] le (C*v) (tableProduct E e d D A T S m C v r)) :
    Γ ⊢[PRAAx] le v (kernelDegree E A d T m * paddedSize E e d D v r) := by
  ipra_rcases lt_or_le r (rowTotal E e d D v v) as hr | hr with [ord,a,pair,cap,out]
  · ipra_rw [padded_active hr]
    ipra_rcases lt_or_le v (kernelDegree E A d T m * indexSize E e d D v r) as big | fit
      with [ord,a,pair,cap,out,hr]
    · exact le_of_lt big
    · exact le_lt_absurd _ out (product_inside ord a pair cap hr fit)
  · ipra_rw [padded_tail hr]
    have hm := pair.andE₂.andE₂.andE₂.andE₁
    have full := kernel_full ord a pair.andE₁ hm
    have inc := (kernel_data ord a pair.andE₁ hm).andE₂.andE₂
    have pos := (subideal_index full a inc).andE₁
    exact le_congr (one_mul v) (.eqRefl _) (mul_le_mul_right v pos)

theorem product_preimage (ord : Γ ⊢[PRAAx] orderData E e d D)
    (a : Γ ⊢[PRAAx] fullIdeal E A d)
    (pair : Γ ⊢[PRAAx] kernelPair E e d T S R m H I J L)
    (cap : Γ ⊢[PRAAx] le (tableFactor e d D) C)
    (hs : Γ ⊢[PRAAx] lt s (rowTotal E e d D v v))
    (test : Γ ⊢[PRAAx] indexTest E e d D T m v s) :
    let r := indexPull E e d D T m v s
    Γ ⊢[PRAAx] lt r (C*v) ⋏ (tableProduct E e d D A T S m C v r ≐ s) := by
  ipra_rcases index_preimage ord a pair hs test as ⟨hr,fit,eq⟩
  exact .andI (lt_of_lt_of_le hr (padded_length v ord cap))
    ((tableProduct_at S C hr fit).eqTrans eq)

#print axioms product_cut
#print axioms product_preimage

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
