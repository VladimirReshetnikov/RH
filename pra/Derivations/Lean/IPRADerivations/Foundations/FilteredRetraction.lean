import IPRADerivations.Foundations.FilteredImageBound

/-! # Comparing filtered counts by a map with a decoder

The decoder need only recover the retained source rows. This
lets us use inverse encodings without a separate injectivity proof. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.FilteredEnumeration

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {K L F G : PTm 2} {param : PTm 1} {N M x y i : PTm n}

def retracts (K L F G : PTm 2) (N M x y : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶ neg (inst2 K (var 0) (Syn.shift x) ≐ zero) ⟶
    let j := inst2 F (var 0) (Syn.shift x)
    lt j (Syn.shift M) ⋏ neg (inst2 L j (Syn.shift y) ≐ zero) ⋏
      inst2 G j (Syn.shift y) ≐ var 0)

ipra_subst retracts [Syn.subst_shift,Syn.shift_subst]

theorem retracts_at (h : Γ ⊢[PRAAx] retracts K L F G N M x y)
    (hi : Γ ⊢[PRAAx] lt i N) (a : Γ ⊢[PRAAx] neg (inst2 K i x ≐ zero)) :
    let j := inst2 F i x
    Γ ⊢[PRAAx] lt j M ⋏ neg (inst2 L j y ≐ zero) ⋏ inst2 G j y ≐ i := by
  intro j
  ipra_elim h at i with [hi,a] using [retracts]

theorem rank_le_of_retraction (p : Γ ⊢[PRAAx] inst1 param x ≐ y)
    (h : Γ ⊢[PRAAx] retracts K L F G N M x y) :
    Γ ⊢[PRAAx] le (rank K N x) (rank L M y) := by
  refine rank_le_of_injection (key := F) p ?_ ?_ ?_
  · unfold boundedKeys
    ipra_enter [hi,a] with [h] using [subst_retracts]
    exact (retracts_at h hi a).andE₁
  · unfold distinctKeys distinctFrom
    ipra_enter [hi,a,hj,b,e] with [h] using [subst_retracts]
    exact (retracts_at h hi a).andE₂.andE₂.eqSymm.eqTrans
      ((congrInst2 G e (.eqRefl _)).eqTrans (retracts_at h hj b).andE₂.andE₂)
  unfold mapsInto
  ipra_enter [hi,a] with [h] using [subst_retracts]
  exact (retracts_at h hi a).andE₂.andE₁

#print axioms rank_le_of_retraction

end LeanProofs.IPRA.Foundations.FilteredEnumeration
