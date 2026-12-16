import IPRADerivations.Foundations.FilteredInjection
import IPRADerivations.Core.SumOrder

/-! # Comparing positions in two filtered lists with different parameters -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.FilteredEnumeration

open_ipra
open BoundedReflection (sgB inst2_sgB)
open LeanProofs.IPRA.Signum (sg sg_zero)
open LeanProofs.IPRA.Common (sg_le_one)
open FiniteGluing (sg_of_ne)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {K L : PTm 2} {x y i j N : PTm n}

def included (K L : PTm 2) (x y N : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶ neg (inst2 K (var 0) (Syn.shift x) ≐ zero) ⟶
    neg (inst2 L (var 0) (Syn.shift y) ≐ zero))

ipra_subst included [Syn.subst_shift,Syn.shift_subst]

theorem included_at (h : Γ ⊢[PRAAx] included K L x y N)
    (hi : Γ ⊢[PRAAx] lt i N) (a : Γ ⊢[PRAAx] neg (inst2 K i x ≐ zero)) :
    Γ ⊢[PRAAx] neg (inst2 L i y ≐ zero) := by
  ipra_elim h at i with [hi,a] using [included,subst_inst2]

private theorem sg_le_of_imp {a b : PTm n}
    (f : Γ ⊢[PRAAx] neg (a ≐ zero) ⟶ neg (b ≐ zero)) :
    Γ ⊢[PRAAx] le (sg a) (sg b) := by
  ipra_rcases eq_or_ne a zero as z | nz with [f]
  · ipra_rw [z,sg_zero] using [sg]
    exact zero_le _
  exact le_congr (.eqRefl _) (sg_of_ne (f.impE nz)).eqSymm (sg_le_one a)

theorem rank_le_of_included (h : Γ ⊢[PRAAx] included K L x y N) (hi : Γ ⊢[PRAAx] le i N) :
    Γ ⊢[PRAAx] le (rank K i x) (rank L i y) := by
  refine sum_le_params _ _ _ _ _ ?_
  ipra_enter [a] with [hi,h] using [subst_included]
  rw [inst2_sgB,inst2_sgB]
  exact sg_le_of_imp (.impI (included_at h.wk (lt_of_lt_of_le a hi).wk .hyp0))

/-- Enlarging a list can only move the item at a given position to the left.
It suffices to include the prefix ending at the item on the smaller list. -/
theorem le_of_rank_inclusion (h : Γ ⊢[PRAAx] included K L x y N)
    (hi : Γ ⊢[PRAAx] lt i N) (a : Γ ⊢[PRAAx] neg (inst2 K i x ≐ zero))
    (e : Γ ⊢[PRAAx] le (rank L j y) (rank K i x)) :
    Γ ⊢[PRAAx] le j i := by
  have b := included_at h hi a
  have bound := le_trans e (rank_le_of_included h (le_of_lt hi))
  ipra_rcases lt_or_le i j as lt | le with [b,bound]
  · exact .botE _ (lt_irrefl _ _ (lt_of_lt_of_le (rank_lt_of_kept L b lt) bound))
  exact le

theorem eq_of_rank_transport (f : Γ ⊢[PRAAx] included K L x y N)
    (g : Γ ⊢[PRAAx] included L K y x N)
    (hi : Γ ⊢[PRAAx] lt i N) (a : Γ ⊢[PRAAx] neg (inst2 K i x ≐ zero))
    (hj : Γ ⊢[PRAAx] lt j N) (b : Γ ⊢[PRAAx] neg (inst2 L j y ≐ zero))
    (e : Γ ⊢[PRAAx] rank K i x ≐ rank L j y) :
    Γ ⊢[PRAAx] i ≐ j :=
  le_antisymm (le_of_rank_inclusion g hj b (le_congr (.eqRefl _) e (le_refl _)))
    (le_of_rank_inclusion f hi a (le_congr (.eqRefl _) e.eqSymm (le_refl _)))

#print axioms rank_le_of_included
#print axioms eq_of_rank_transport

end LeanProofs.IPRA.Foundations.FilteredEnumeration
