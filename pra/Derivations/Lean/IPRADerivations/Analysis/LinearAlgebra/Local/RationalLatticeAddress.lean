import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLevelResidue
import IPRADerivations.Foundations.PositiveRadixPair

/-! # One bounded address for a lattice described by residues

Store b−1 in the low digit and the residue matrix in the rest.
If b ≤ C, the address is below C (C^d)^d. Even an arbitrary
address decodes to a full integral lattice when C is positive. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalLevelResidue

open_ipra
open LeanProofs.IPRA.Foundations.PositiveRadixPair (pack subst_pack pack_lt index
  subst_index index_pack index_bounds word subst_word word_pack)
open RationalIntegralAdjugate (weight subst_weight)
open RationalIntegralBlocks (integerRect)
open RationalLatticeBox (readRect_integer)

variable {n : ℕ} {Γ : List (Fm PTm n)} {C d R : PTm n}

def addressLimit (C d : PTm n) := C * pw (pw C d) d
def address (C d R : PTm n) := pack C (weight R d) (key R d)
def candidate (C d j : PTm n) := decode d (index C j) (word C j)

ipra_subst addressLimit
ipra_subst address [subst_pack,subst_weight,subst_key]
ipra_subst candidate [subst_decode,subst_index,subst_word]

theorem address_lt (nz : Γ ⊢[PRAAx] le one (weight R d))
    (cap : Γ ⊢[PRAAx] le (weight R d) C) :
    Γ ⊢[PRAAx] lt (address C d R) (addressLimit C d) :=
  pack_lt nz cap (lt_of_lt_of_le (key_lt nz) (pw_le_pw d (pw_le_pw d cap)))

theorem candidate_address (nz : Γ ⊢[PRAAx] le one (weight R d))
    (cap : Γ ⊢[PRAAx] le (weight R d) C) :
    Γ ⊢[PRAAx] candidate C d (address C d R) ≐ encoded R d := by
  unfold candidate address encoded
  ipra_congr_app decode [.eqRefl d, index_pack _ nz cap, word_pack _ nz cap] using [subst_decode]

theorem candidate_spec (d j : PTm n) (hc : Γ ⊢[PRAAx] le one C) :
    let A := candidate C d j
    Γ ⊢[PRAAx] integerRect A d d ⋏ le one (weight A d) ⋏ le (weight A d) (pw C d) := by
  ipra_rcases index_bounds j hc as ⟨pos,cap⟩
  have a := RationalLevelBasis.index (readRect_integer (index C j) d d (word C j)) pos (le_refl d)
  exact .andI a.andE₁ (.andI a.andE₂.andE₁ (le_trans a.andE₂.andE₂ (pw_le_pw d cap)))

#print axioms subst_addressLimit
#print axioms subst_address
#print axioms subst_candidate
#print axioms address_lt
#print axioms candidate_address
#print axioms candidate_spec

end LeanProofs.IPRA.Analysis.RationalLevelResidue
