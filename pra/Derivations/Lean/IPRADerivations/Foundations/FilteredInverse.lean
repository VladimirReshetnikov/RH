import IPRADerivations.Foundations.FilteredSurjection
import IPRADerivations.Foundations.FilteredPreimage

/-! # Inverting a filtered endomorphism by bounded search

An injective map that preserves a finite filtered set has a computable
two-sided inverse there. -/

set_option autoImplicit false
set_option maxHeartbeats 550000

namespace LeanProofs.IPRA.Foundations.FilteredEnumeration

open_ipra exports
open LeanProofs.IPRA.Foundations.BoundedReflection (one_ne_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {K L F G : PTm 2} {N M x y u v i j : PTm n}

theorem injective_via (h : Γ ⊢[PRAAx] retractsVia K L F G N M x y u v)
    (hi : Γ ⊢[PRAAx] lt i N) (a : Γ ⊢[PRAAx] neg (inst2 K i x ≐ zero))
    (hj : Γ ⊢[PRAAx] lt j N) (b : Γ ⊢[PRAAx] neg (inst2 K j x ≐ zero))
    (e : Γ ⊢[PRAAx] inst2 F i u ≐ inst2 F j u) :
    Γ ⊢[PRAAx] i ≐ j :=
  (retractsVia_at h hi a).andE₂.andE₂.eqSymm.eqTrans
    ((congrInst2 _ e (.eqRefl _)).eqTrans (retractsVia_at h hj b).andE₂.andE₂)

def inverseKey (K F : PTm 2) : PTm 2 :=
  preimage K F (fstT (var 1)) (sndT (var 1)) (sndT (var 1)) (var 0)

theorem inverseKey_at (K F : PTm 2) (N x j : PTm n) :
    Γ ⊢[PRAAx] inst2 (inverseKey K F) j (pairT N x) ≐ preimage K F N x x j := by
  ipra_eval [inverseKey,subst_preimage]

theorem key_permutation (h : Γ ⊢[PRAAx] boundedKeys K F N N x)
    (s : Γ ⊢[PRAAx] distinctKeys K F N x)
    (c : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ neg (inst2 K (var 0) (Syn.shift x) ≐ zero) ⟶
      neg (inst2 K (inst2 F (var 0) (Syn.shift x)) (Syn.shift x) ≐ zero))) :
    Γ ⊢[PRAAx] retractsVia K K F (inverseKey K F) N N x x x (pairT N x) := by
  unfold retractsVia
  ipra_enter [hi,a] with [h,s] using [subst_boundedKeys,subst_distinctKeys]
  ipra_scope i sh Δ shifting [x]
  have w := preimage_spec F x' hi a
  exact .andI (key_lt h hi a) (.andI ((c.allOpen.wk.wk.impE hi).impE a)
    ((inverseKey_at _ _ _ _ _).eqTrans (key_injective s w.andE₁ w.andE₂.andE₁ hi a w.andE₂.andE₂)))

theorem one_kept (i x : PTm n) : Γ ⊢[PRAAx] neg (inst2 one i x ≐ zero) := by
  simp only [inst2,one,ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero]
  exact .impI (one_ne_zero _ .hyp0)

theorem full_preimage (h : Γ ⊢[PRAAx] boundedKeys one F N N x)
    (s : Γ ⊢[PRAAx] distinctKeys one F N x) (hj : Γ ⊢[PRAAx] lt j N) :
    let i := preimage one F N x x j
    Γ ⊢[PRAAx] lt i N ⋏ inst2 F i x ≐ j := by
  have p := key_permutation h s (by
    ipra_enter [_hi,_a]
    exact one_kept _ _)
  have a := retractsVia_at (reverse_via p (.eqRefl _)) hj (one_kept _ _)
  exact .andI (lt_congr (inverseKey_at _ _ _ _ _) (.eqRefl _) a.andE₁)
    ((congrInst2 _ (inverseKey_at _ _ _ _ _).eqSymm (.eqRefl _)).eqTrans a.andE₂.andE₂)

#print axioms key_permutation
#print axioms full_preimage

end LeanProofs.IPRA.Foundations.FilteredEnumeration
