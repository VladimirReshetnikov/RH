import IPRADerivations.Foundations.FiniteKeyLookup
import IPRADerivations.Core.RewriteTactics

/-! # Representatives of keys in a filtered table

The first component of the lookup key records only whether the row
is disabled. Distinct nonzero filter values therefore give the same
representative when their keys agree. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.FilteredKeyLookup

open_ipra
open FiniteKeyLookup (lookup subst_lookup)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {K key : PTm 2} {N x i j : PTm n}

def tagged (K key : PTm 2) := pairT (eqb K zero) key

def anchor (K key : PTm 2) (N x i : PTm n) :=
  lookup (tagged K key) N x (inst2 (tagged K key) i x)

ipra_subst anchor [subst_lookup]

theorem tagged_at (K key : PTm 2) (i x : PTm n) :
    inst2 (tagged K key) i x = pairT (eqb (inst2 K i x) zero) (inst2 key i x) := by
  simp [tagged,inst2]

private theorem unpack {a b c d : PTm n} (h : Γ ⊢[PRAAx] pairT a b ≐ pairT c d) :
    Γ ⊢[PRAAx] a ≐ c ⋏ b ≐ d := by
  refine .andI ((fst_pair a b).eqSymm.eqTrans ?_) ((snd_pair a b).eqSymm.eqTrans ?_)
  · ipra_rw [h,fst_pair]
  · ipra_rw [h,snd_pair]

theorem hit (key : PTm 2) (hi : Γ ⊢[PRAAx] lt i N)
    (on : Γ ⊢[PRAAx] neg (inst2 K i x ≐ zero)) :
    let a := anchor K key N x i
    Γ ⊢[PRAAx] lt a N ⋏ neg (inst2 K a x ≐ zero) ⋏ inst2 key i x ≐ inst2 key a x := by
  intro a
  have found := FiniteKeyLookup.hit (key := tagged K key) hi (.eqRefl (inst2 (tagged K key) i x))
  have eq : Γ ⊢[PRAAx] inst2 (tagged K key) a x ≐ inst2 (tagged K key) i x := found.andE₂
  rw [tagged_at,tagged_at] at eq
  have parts := unpack eq
  have off := parts.andE₁.eqTrans (eqb_of_ne on)
  exact .andI found.andE₁ (.andI (.impI (succ_ne_zero ((eqb_of_eq Prf.hyp0).eqSymm.eqTrans off.wk)))
    parts.andE₂.eqSymm)

theorem same (N : PTm n) (on : Γ ⊢[PRAAx] neg (inst2 K i x ≐ zero))
    (yes : Γ ⊢[PRAAx] neg (inst2 K j x ≐ zero))
    (e : Γ ⊢[PRAAx] inst2 key i x ≐ inst2 key j x) :
    Γ ⊢[PRAAx] anchor K key N x i ≐ anchor K key N x j := by
  unfold anchor
  rw [tagged_at,tagged_at]
  ipra_rw [eqb_of_ne on,eqb_of_ne yes,e] using [subst_lookup]

#print axioms hit
#print axioms same

end LeanProofs.IPRA.Foundations.FilteredKeyLookup
