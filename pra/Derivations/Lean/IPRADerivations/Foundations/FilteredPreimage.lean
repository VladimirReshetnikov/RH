import IPRADerivations.Foundations.FilteredProductBound

/-! # Recovering retained rows from their images

Search the filtered list for the first preimage. Injectivity on
retained rows makes this a left inverse on the filtered domain.
The filter and the map can take different parameters. -/

set_option autoImplicit false
set_option maxHeartbeats 750000

namespace LeanProofs.IPRA.Foundations.FilteredEnumeration

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)} {K A : PTm 2} {N x u i : PTm n}

private def matchesKey (K A : PTm 2) : PTm 2 :=
  inst2 K (var 0) (fstT (var 1)) *
    eqb (inst2 A (var 0) (fstT (sndT (var 1)))) (sndT (sndT (var 1)))

private theorem matchesKey_at (K A : PTm 2) (i x u r : PTm n) :
    Γ ⊢[PRAAx] inst2 (matchesKey K A) i (pairT x (pairT u r)) ≐ inst2 K i x * eqb (inst2 A i u) r := by
  ipra_eval [matchesKey,subst_eqb,subst_inst2]
  exact congrMul (congrInst2 K (.eqRefl _) (fst_pair _ _))
    (by
      change Γ ⊢[PRAAx] eqb (inst2 A i (fstT (sndT (pairT x (pairT u r))))) r ≐ _
      ipra_rw [snd_pair,fst_pair] using [subst_eqb,subst_inst2])

def preimage (K A : PTm 2) (N x u r : PTm n) :=
  sel (matchesKey K A) zero N (pairT x (pairT u r))

ipra_subst preimage [FilteredEnumerationCode.subst_sel]

theorem preimage_spec (A : PTm 2) (u : PTm n) (hi : Γ ⊢[PRAAx] lt i N)
    (a : Γ ⊢[PRAAx] neg (inst2 K i x ≐ zero)) :
    let j := preimage K A N x u (inst2 A i u)
    Γ ⊢[PRAAx] lt j N ⋏ neg (inst2 K j x ≐ zero) ⋏ inst2 A j u ≐ inst2 A i u := by
  intro j
  have b : Γ ⊢[PRAAx] neg (inst2 (matchesKey K A) i (pairT x (pairT u (inst2 A i u))) ≐ zero) := by
    ipra_rw [matchesKey_at,eqb_of_eq (.eqRefl _),Common.mul_one_right]
    exact a
  have sel := sel_spec (matchesKey K A)
    (lt_of_le_of_lt (zero_le _) (rank_lt_size _ hi b))
  have hit := sel.andE₂.andE₁
  ipra_rw [matchesKey_at] at hit
  refine .andI sel.andE₁ (.andI (.impI (hit.wk.impE ?_)) ?_)
  · exact (congrMul Prf.hyp0 (.eqRefl _)).eqTrans (zero_mul _)
  ipra_rcases eq_or_ne (inst2 A j u) (inst2 A i u) as e | ne with [hit]
  · exact e
  exact .botE _ (hit.impE ((congrMul (.eqRefl _) (eqb_of_ne ne)).eqTrans (mul_zero _)))

theorem preimage_eq (sep : Γ ⊢[PRAAx] separates K A A N x u u) (hi : Γ ⊢[PRAAx] lt i N)
    (a : Γ ⊢[PRAAx] neg (inst2 K i x ≐ zero)) :
    Γ ⊢[PRAAx] preimage K A N x u (inst2 A i u) ≐ i := by
  have h := preimage_spec A u hi a
  exact separates_at sep h.andE₁ h.andE₂.andE₁ hi a h.andE₂.andE₂ h.andE₂.andE₂

#print axioms preimage_eq

end LeanProofs.IPRA.Foundations.FilteredEnumeration
