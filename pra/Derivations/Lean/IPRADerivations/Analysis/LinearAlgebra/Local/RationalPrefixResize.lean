import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIndexResize

/-! # The prefix and the table built at its own cutoff

Both directions use the same change of grid. The prefix bound is on
the source when shrinking the grid and on the target when enlarging it. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations

theorem rowTotal_mono {n : ℕ} {Γ : List (Fm PTm n)} {u w : PTm n}
    (E e d D v : PTm n) (h : Γ ⊢[PRAAx] le u w) :
    Γ ⊢[PRAAx] le (rowTotal E e d D v u) (rowTotal E e d D v w) :=
  FilteredEnumeration.rank_mono rowProgram (mul_le_mul_right _ h) (rowParams E e d D v)

variable {Γ : List (Fm PTm 1)} {E e d D v t r s : PTm 1}

theorem resize_down (ord : Γ ⊢[PRAAx] orderData E e d D)
    (ht : Γ ⊢[PRAAx] le t v)
    (hr : Γ ⊢[PRAAx] lt r (rowTotal E e d D v t)) :
    let s := resizeIndex E e d D v t r
    Γ ⊢[PRAAx] lt s (rowTotal E e d D t t) ⋏ (resizeIndex E e d D t v s ≐ r) := by
  have active := lt_of_lt_of_le hr (rowTotal_mono E e d D v ht)
  ipra_rcases resize_index ord active ((index_prefix t active).iffMpr hr) as ⟨hs,_,_,back⟩
  exact .andI hs back

theorem resize_up (ord : Γ ⊢[PRAAx] orderData E e d D)
    (ht : Γ ⊢[PRAAx] le t v)
    (hs : Γ ⊢[PRAAx] lt s (rowTotal E e d D t t)) :
    let r := resizeIndex E e d D t v s
    Γ ⊢[PRAAx] lt r (rowTotal E e d D v t) ⋏ (resizeIndex E e d D v t r ≐ s) := by
  have small := (index_size_bounds hs).andE₂
  ipra_rcases resize_index ord hs (le_trans small ht) as ⟨hr,size,_,back⟩
  exact .andI ((index_prefix t hr).iffMp (le_congr size.eqSymm (.eqRefl _) small)) back

#print axioms rowTotal_mono
#print axioms resize_down
#print axioms resize_up

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
