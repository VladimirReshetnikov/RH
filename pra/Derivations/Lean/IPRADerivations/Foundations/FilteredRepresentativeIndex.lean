import IPRADerivations.Foundations.FilteredRepresentatives

/-! # Dense indices for keys of retained rows

Rank the first retained row of each key. Selection recovers that
representative, so two retained rows have equal indices exactly
when their keys agree. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.FilteredEnumeration

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

def repCount (K key : PTm 2) (N x u : PTm n) :=
  rank (repMask K key) N (repArgs N x u)

def repIndex (K key : PTm 2) (N x u i : PTm n) :=
  rank (repMask K key) (representative K key N x u i) (repArgs N x u)

def repRow (K key : PTm 2) (N x u r : PTm n) :=
  sel (repMask K key) r N (repArgs N x u)

ipra_subst repCount [rank,subst_repArgs]
ipra_subst repIndex [rank,subst_representative,subst_repArgs]
ipra_subst repRow [FilteredEnumerationCode.subst_sel,subst_repArgs]

theorem rep_row (K key : PTm 2) (N x u r : PTm n)
    (hr : Γ ⊢[PRAAx] lt r (repCount K key N x u)) :
    let i := repRow K key N x u r
    Γ ⊢[PRAAx] lt i N ⋏ neg (inst2 K i x ≐ zero) ⋏ repIndex K key N x u i ≐ r := by
  intro i
  have hit := sel_spec (repMask K key) (P := N) (p := repArgs N x u) hr
  have a := (rep_mask_iff K key N x u i).iffMp hit.andE₂.andE₁
  exact .andI hit.andE₁ (.andI a.andE₁
    ((congrAp2 _ a.andE₂ (.eqRefl (repArgs N x u))).eqTrans hit.andE₂.andE₂))

theorem rep_index (K key : PTm 2) (N x u i : PTm n)
    (hi : Γ ⊢[PRAAx] lt i N) (ai : Γ ⊢[PRAAx] neg (inst2 K i x ≐ zero)) :
    Γ ⊢[PRAAx] lt (repIndex K key N x u i) (repCount K key N x u) ⋏
      repRow K key N x u (repIndex K key N x u i) ≐ representative K key N x u i := by
  ipra_rcases representative_spec K key N x u i hi ai as ⟨hj,aj,_e⟩
  exact .andI (rank_lt_size _ hj aj) (sel_rank _ hj aj)

theorem rep_key (K key : PTm 2) (N x u i : PTm n)
    (hi : Γ ⊢[PRAAx] lt i N) (ai : Γ ⊢[PRAAx] neg (inst2 K i x ≐ zero)) :
    Γ ⊢[PRAAx] inst2 key (repRow K key N x u (repIndex K key N x u i)) u ≐ inst2 key i u :=
  (congrInst2 key (rep_index K key N x u i hi ai).andE₂ (.eqRefl u)).eqTrans
    (representative_spec K key N x u i hi ai).andE₂.andE₂

theorem rep_index_same (K key : PTm 2) (N x u i j : PTm n)
    (e : Γ ⊢[PRAAx] inst2 key i u ≐ inst2 key j u) :
    Γ ⊢[PRAAx] repIndex K key N x u i ≐ repIndex K key N x u j :=
  congrAp2 _ (representative_same K key N x u i j e) (.eqRefl _)

theorem rep_index_iff (K key : PTm 2) (N x u i j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i N) (ai : Γ ⊢[PRAAx] neg (inst2 K i x ≐ zero))
    (hj : Γ ⊢[PRAAx] lt j N) (aj : Γ ⊢[PRAAx] neg (inst2 K j x ≐ zero)) :
    Γ ⊢[PRAAx] Fm.iff (repIndex K key N x u i ≐ repIndex K key N x u j)
      (inst2 key i u ≐ inst2 key j u) := by
  have a := rep_key K key N x u i hi ai
  have b := rep_key K key N x u j hj aj
  refine .iffI ?_ (.impI (rep_index_same K key N x u i j .hyp0))
  ipra_enter [e] with [a,b]
  ipra_rw [e] at a using [subst_repRow,subst_inst2]
  exact a.eqSymm.eqTrans b

#print axioms subst_repCount
#print axioms subst_repIndex
#print axioms subst_repRow
#print axioms rep_row
#print axioms rep_index
#print axioms rep_key
#print axioms rep_index_same
#print axioms rep_index_iff

end LeanProofs.IPRA.Foundations.FilteredEnumeration
