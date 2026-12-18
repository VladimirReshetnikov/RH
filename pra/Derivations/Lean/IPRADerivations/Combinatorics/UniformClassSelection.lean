import IPRADerivations.Combinatorics.UniformClasses
import IPRADerivations.Foundations.FilteredRetraction

/-! # Select an initial interval of classes and count its members -/

set_option autoImplicit false
set_option maxHeartbeats 560000

namespace LeanProofs.IPRA.Foundations.BoundedClasses

open_ipra exports
open BoundedReflection (one_ne_zero inst2_sgB)
open FilteredEnumeration (rank rank_le_of_retraction retracts)
open FilteredEnumerationCode (count)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E A D : PTm 3} {N R z h i j : PTm n}

def prefixTest (E : PTm 3) : PTm 2 :=
  monus (sndT (fstT (var 1))) (index E (fstT (fstT (var 1))) (sndT (var 1)) (var 0))

theorem prefix_at (E : PTm 3) (N R z i : PTm n) :
    Γ ⊢[PRAAx] inst2 (prefixTest E) i (data N R z) ≐ monus R (index E N z i) := by
  ipra_eval [prefixTest,data,subst_index]

theorem prefix_hit (e : Γ ⊢[PRAAx] lt (index E N z i) R) :
    Γ ⊢[PRAAx] neg (inst2 (prefixTest E) i (data N R z) ≐ zero) := by
  refine .impI ?_
  exact lt_irrefl _ _ (lt_of_lt_of_le e.wk ((prefix_at _ _ _ _ _).eqSymm.eqTrans Prf.hyp0))

theorem prefix_read (e : Γ ⊢[PRAAx] neg (inst2 (prefixTest E) i (data N R z) ≐ zero)) :
    Γ ⊢[PRAAx] lt (index E N z i) R :=
  .orE (lt_or_le _ _) Prf.hyp0 (.botE _ (e.wk.impE ((prefix_at _ _ _ _ _).eqTrans Prf.hyp0)))

theorem prefix_eq (R : PTm n) (u : Γ ⊢[PRAAx] laws E N z) (hi : Γ ⊢[PRAAx] lt i N)
    (hj : Γ ⊢[PRAAx] lt j N) (e : Γ ⊢[PRAAx] inst3 E i j z ≐ zero) :
    Γ ⊢[PRAAx] inst2 (prefixTest E) i (data N R z) ≐ inst2 (prefixTest E) j (data N R z) :=
  (prefix_at _ _ _ _ _).eqTrans ((congrMonus (.eqRefl _) (index_eq u hi hj e)).eqTrans
    (prefix_at _ _ _ _ _).eqSymm)

theorem prefix_count (u : Γ ⊢[PRAAx] uniform E A D N h z) (hr : Γ ⊢[PRAAx] le R (size E N z)) :
    Γ ⊢[PRAAx] count (prefixTest E) N (data N R z) ≐ h*R := by
  let t := data N R z
  have id : Γ ⊢[PRAAx] inst1 (var 0) t ≐ t := .eqRefl _
  have all : Γ ⊢[PRAAx] rank one (h*R) t ≐ h*R := by
    refine Prf.eqTrans ?_ (sum_one_body (h*R) t)
    apply sum_congr_bounded
    ipra_enter [_hi]
    rw [inst2_sgB,show ∀ i z : PTm (n+1), inst2 (one : PTm 2) i z = one by simp [inst2]]
    exact Signum.sg_succ _
  refine Prf.eqTrans (le_antisymm ?_ ?_) all
  · refine rank_le_of_retraction (F := unpack E D) (G := pack E A) id ?_
    dsimp only [retracts,t]
    ipra_enter [hi,a] with [u] using [subst_uniform,subst_data,subst_inst2]
    have e := unpack_spec u hi (prefix_read a)
    refine .andI e.andE₁ (.andI ?_ e.andE₂)
    rw [show ∀ i z : PTm (n+1), inst2 (one : PTm 2) i z = one by simp [inst2]]
    exact .impI (BoundedReflection.one_ne_zero _ Prf.hyp0)
  refine rank_le_of_retraction (F := pack E A) (G := unpack E D) id ?_
  dsimp only [retracts,t]
  ipra_enter [hi,_a] with [u,hr] using [subst_uniform,subst_size,subst_data,subst_inst2]
  have e := pack_spec u hr hi
  exact .andI e.andE₁ (.andI (prefix_hit e.andE₂.andE₂) e.andE₂.andE₁)

#print axioms prefix_read
#print axioms prefix_eq
#print axioms prefix_count

end LeanProofs.IPRA.Foundations.BoundedClasses
