import IPRADerivations.Combinatorics.SignedBoxShell
import IPRADerivations.Core.BinderTactics
import IPRADerivations.Core.IntegerEquality
import IPRADerivations.Core.IntOrder
import IPRADerivations.Core.OffsetOrder
import IPRADerivations.Core.RewriteTactics
import IPRADerivations.Foundations.RadixUniqueness

/-! # Signed coordinates determine the shell and the rank

A boundary coordinate forces the radius in any other representation
to be at least as large. Once both radii agree, cancellation of the
common offset gives equality of radix digits. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.Combinatorics.SignedBoxShell

open_ipra
open LeanProofs.IPRA.Common (ad)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceCoefficientReductionRadix (eq_of_digits)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E : PTm 3}
variable {d H r s w v i k p t u : PTm n}

/-- The stored digits may differ if the two signed offsets differ. -/
def sameEntries (d r w s v : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift d) ⟶
    ZT.eq ⟨first (Syn.shift r) (Syn.shift w) (var 0),Syn.shift r⟩
      ⟨first (Syn.shift s) (Syn.shift v) (var 0),Syn.shift s⟩)

ipra_subst sameEntries [ZT.eq,subst_first]

theorem sameEntries_at (h : Γ ⊢[PRAAx] sameEntries d r w s v)
    (hi : Γ ⊢[PRAAx] lt i d) :
    Γ ⊢[PRAAx] ZT.eq ⟨first r w i,r⟩ ⟨first s v i,s⟩ := by
  ipra_elim h at i with [hi] using [sameEntries,ZT.eq,subst_first]

theorem sameEntries_symm (h : Γ ⊢[PRAAx] sameEntries d r w s v) :
    Γ ⊢[PRAAx] sameEntries d s v r w := by
  unfold sameEntries at h ⊢
  exact .allImpI (ZT.eq_symm h.allImpOpen)

theorem boundary_le (hk : Γ ⊢[PRAAx] lt k H) (hb : Γ ⊢[PRAAx] boundary H r w k)
    (h : Γ ⊢[PRAAx] sameEntries (two*H) r w s v) :
    Γ ⊢[PRAAx] le r s := by
  have bound (j : PTm n) (hj : Γ ⊢[PRAAx] lt j (two*H)) :
      Γ ⊢[PRAAx] le (ad (first r w j) r) s := by
    have e := IntOrder.zabs_congr (ZT.toZ_eq (sameEntries_at h hj))
    exact le_congr e.eqSymm (.eqRefl _) (first_le s v j)
  have span : Γ ⊢[PRAAx] H+H ≐ two*H := by ipra_ring
  have a := bound k (lt_congr (.eqRefl _) span (Order.lt_add_right H hk))
  have b := bound (H+k) (lt_congr (.eqRefl _) span (Order.add_lt_add_left H hk))
  exact .orE hb (le_congr Prf.hyp0 (.eqRefl _) a.wk) (le_congr Prf.hyp0 (.eqRefl _) b.wk)

theorem word_eq_of_sameEntries (hw : Γ ⊢[PRAAx] lt w (capacity H r))
    (hv : Γ ⊢[PRAAx] lt v (capacity H s)) (hr : Γ ⊢[PRAAx] r ≐ s)
    (h : Γ ⊢[PRAAx] sameEntries (two*H) r w s v) :
    Γ ⊢[PRAAx] w ≐ v := by
  ipra_rw [hr] at hw using [subst_capacity]
  ipra_rw [hr] at h using [subst_sameEntries]
  unfold sameEntries at h
  refine eq_of_digits (radix s) (two*H) w v (Common.one_le_of_pos (Common.succ_pos _)) hw hv ?_
  simp only [Syn.shift,subst_radix]
  exact add_right_cancel (c := Syn.shift s) h.allImpOpen

/-- The same signed array cannot occur at two distinct selected addresses. -/
theorem address_unique (ht : Γ ⊢[PRAAx] lt t (size E H r p))
    (hu : Γ ⊢[PRAAx] lt u (size E H s p))
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (two*H)) ⟶
      ZT.eq ⟨first (Syn.shift r) (Syn.shift (word E H r p t)) (var 0),Syn.shift r⟩
        ⟨first (Syn.shift s) (Syn.shift (word E H s p u)) (var 0),Syn.shift s⟩)) :
    Γ ⊢[PRAAx] (r ≐ s) ⋏ (t ≐ u) := by
  have a := witness_spec ht
  have b := witness_spec hu
  have hr := le_antisymm (boundary_le a.andE₁ a.andE₂ h)
    (boundary_le b.andE₁ b.andE₂ (sameEntries_symm h))
  have hw := word_eq_of_sameEntries (word_lt ht) (word_lt hu) hr h
  refine .andI hr ((index_word ht).eqSymm.eqTrans (.eqTrans ?_ (index_word hu)))
  ipra_rw [hw,hr] using [subst_index]

#print axioms sameEntries_at
#print axioms sameEntries_symm
#print axioms boundary_le
#print axioms word_eq_of_sameEntries
#print axioms address_unique

end LeanProofs.IPRA.Combinatorics.SignedBoxShell
