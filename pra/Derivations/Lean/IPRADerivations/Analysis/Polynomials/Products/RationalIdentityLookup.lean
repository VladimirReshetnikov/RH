import IPRADerivations.Analysis.Polynomials.Products.RationalAddressMap
import IPRADerivations.Foundations.RuntimePermutationWords

/-! # Total address lookup preserving every valid index

Using the identity dictionary on a nonempty prefix sends an arbitrary
index to its remainder modulo the prefix length. Every valid address
is unchanged and every resulting address lies inside the prefix. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalAddressMap

open_ipra
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (identity identity_lookup)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open RationalAddressScale (address address_indices)
open RationalMatrixAlgebra (cell_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)} {k j L : PTm n}

def indexPool (k : PTm n) := pairT (pred k) zero

ipra_subst indexPool

theorem identity_lookup_at (j : PTm n) (hk : Γ ⊢[PRAAx] le one k) :
    Γ ⊢[PRAAx] get (redirect (indexPool k) (identity k)) j ≐ rem j k := by
  have e := Common.pos_of_one_le hk
  have p : Γ ⊢[PRAAx] succ (fstT (indexPool k)) ≐ k :=
    (congrSucc (fst_pair (pred k) zero)).eqTrans e.eqSymm
  refine (get_pair _ _ _).eqTrans ?_
  ipra_rw [p]
  exact identity_lookup _ _ (div_mod_at e).andE₂

theorem identity_lookup_valid (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] get (redirect (indexPool k) (identity k)) j ≐ j := by
  have hk := le_trans (Common.one_le_succ _) hj
  exact (identity_lookup_at _ hk).eqTrans (Division.div_mod_of_lt (Common.pos_of_one_le hk) hj).andE₂

theorem identity_address {f : PTm 2} {y y' d h u : PTm n}
    (hl : Γ ⊢[PRAAx] le one (length L)) (hu : Γ ⊢[PRAAx] lt u (d*h*k))
    (eq : let t := quo (quo u k) h
      let B := redirect (indexPool (length L)) (identity (length L))
      Γ ⊢[PRAAx] inst2 f t y' ≐ matrix B (inst2 f t y) h k) :
    Γ ⊢[PRAAx] lt (address f y' h k u) (length L) := by
  have a := (address_indices hu).andE₂
  have e := (cell_congr eq (.eqRefl _) (.eqRefl _)).eqTrans (matrix_at _ _ _ _ _ _ a.andE₁ a.andE₂)
  exact lt_congr (e.eqTrans (identity_lookup_at _ hl)).eqSymm (.eqRefl _)
    (div_mod_at (Common.pos_of_one_le hl)).andE₂

#print axioms identity_lookup_valid
#print axioms identity_address

end LeanProofs.IPRA.Analysis.RationalAddressMap
