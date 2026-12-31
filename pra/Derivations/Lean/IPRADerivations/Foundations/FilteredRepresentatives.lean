import IPRADerivations.Foundations.FilteredKeyParameters

/-! # One representative per key in a filtered enumeration

For each retained row, search the original interval for the first
retained row with its key. A second filter keeps exactly the fixed
points of this search among the retained rows. Their keys are distinct,
so an upper bound on the keys bounds the number of representatives. -/

set_option autoImplicit false
set_option maxHeartbeats 750000

namespace LeanProofs.IPRA.Foundations.FilteredEnumeration

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

def repArgs (N x u : PTm n) := pairT N (pairT x u)

def representative (K key : PTm 2) (N x u i : PTm n) :=
  preimage K key N x u (inst2 key i u)

ipra_subst repArgs [subst_pairT]
ipra_subst representative [subst_preimage,subst_inst2]

def repMask (K key : PTm 2) : PTm 2 :=
  let x := fstT (sndT (var 1))
  let u := sndT (sndT (var 1))
  inst2 K (var 0) x * eqb (representative K key (fstT (var 1)) x u (var 0)) (var 0)

theorem rep_mask_at (K key : PTm 2) (N x u i : PTm n) :
    Γ ⊢[PRAAx] inst2 (repMask K key) i (repArgs N x u) ≐
      inst2 K i x * eqb (representative K key N x u i) i := by
  ipra_eval! [repMask,repArgs,subst_representative,subst_eqb,subst_inst2]

theorem rep_mask_iff (K key : PTm 2) (N x u i : PTm n) :
    Γ ⊢[PRAAx] Fm.iff (neg (inst2 (repMask K key) i (repArgs N x u) ≐ zero))
      (neg (inst2 K i x ≐ zero) ⋏ representative K key N x u i ≐ i) := by
  ipra_rw [rep_mask_at]
  refine .iffI ?_ ?_
  · ipra_enter [on]
    refine .andI (.impI (on.wk.impE ((congrMul Prf.hyp0 (.eqRefl _)).eqTrans (zero_mul _)))) ?_
    ipra_rcases eq_or_ne (representative K key N x u i) i as hit | miss with [on]
    · exact hit
    exact .botE _ (on.impE (mul_eq_zero_of_right (eqb_of_ne miss)))
  ipra_enter [h]
  ipra_rw [eqb_of_eq h.andE₂,Common.mul_one_right]
  exact h.andE₁

theorem representative_same (K key : PTm 2) (N x u i j : PTm n)
    (e : Γ ⊢[PRAAx] inst2 key i u ≐ inst2 key j u) :
    Γ ⊢[PRAAx] representative K key N x u i ≐ representative K key N x u j := by
  unfold representative
  ipra_rw [e] using [subst_preimage]

theorem representative_spec (K key : PTm 2) (N x u i : PTm n)
    (hi : Γ ⊢[PRAAx] lt i N) (ai : Γ ⊢[PRAAx] neg (inst2 K i x ≐ zero)) :
    let j := representative K key N x u i
    Γ ⊢[PRAAx] lt j N ⋏ neg (inst2 (repMask K key) j (repArgs N x u) ≐ zero) ⋏
      inst2 key j u ≐ inst2 key i u := by
  intro j
  ipra_rcases preimage_spec key u hi ai as ⟨hj,aj,e⟩
  exact .andI hj (.andI ((rep_mask_iff K key N x u j).iffMpr
    (.andI aj (representative_same K key N x u j i e))) e)

theorem representative_distinct (K key : PTm 2) (N x u : PTm n) :
    Γ ⊢[PRAAx] distinctVia (repMask K key) key N (repArgs N x u) u := by
  unfold distinctVia distinctFromVia
  ipra_enter [_hi,ai,_hj,aj,e] using [subst_repArgs]
  ipra_scope [i,j] sh Δ
  have r := ((rep_mask_iff K key (sh N) (sh x) (sh u) i).iffMp ai).andE₂
  have s := ((rep_mask_iff K key (sh N) (sh x) (sh u) j).iffMp aj).andE₂
  exact r.eqSymm.eqTrans ((representative_same K key _ _ _ _ _ e).eqTrans s)

theorem representative_count (K key : PTm 2) (N R x u : PTm n)
    (ran : Γ ⊢[PRAAx] boundedVia K key N R x u) :
    Γ ⊢[PRAAx] le (rank (repMask K key) N (repArgs N x u)) R := by
  refine rank_bound_via ?_ (representative_distinct K key N x u)
  unfold boundedVia
  ipra_enter [hi,ai] with [ran] using [subst_boundedVia,subst_repArgs]
  exact key_lt_via ran hi ((rep_mask_iff K key _ _ _ _).iffMp ai).andE₁

#print axioms subst_repArgs
#print axioms subst_representative
#print axioms rep_mask_at
#print axioms rep_mask_iff
#print axioms representative_same
#print axioms representative_spec
#print axioms representative_distinct
#print axioms representative_count

end LeanProofs.IPRA.Foundations.FilteredEnumeration
