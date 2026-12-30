import IPRADerivations.Combinatorics.SignedBoxPacking
import IPRADerivations.Core.OffsetOrder
import IPRADerivations.Foundations.SignedRadius

/-! # An address for a nonzero signed vector

The largest absolute coefficient supplies both the radius and a
boundary coordinate. A positive radius also rules out an empty
vector, so no assumption on the block length is needed. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Combinatorics.SignedBoxShell

open_ipra


open LeanProofs.IPRA.Common (ad)
open LeanProofs.IPRA.ZB (radius radiusIndex radius_le radius_spec radius_nonempty subst_radius)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def shell (f : ZB) (H x : PTm n) := radius f (two*H) x
def encode (f : ZB) (H x : PTm n) := pack f H (shell f H x) x
def position (E : PTm 3) (f : ZB) (H p x : PTm n) :=
  index E H (shell f H x) p (encode f H x)

ipra_subst shell [subst_radius,two]
ipra_subst encode [subst_pack,subst_shell]
ipra_subst position [subst_index,subst_encode,subst_shell]

theorem encode_at (f : ZB) (H x i : PTm n) (hi : Γ ⊢[PRAAx] lt i (two*H)) :
    Γ ⊢[PRAAx] ZT.eq ⟨first (shell f H x) (encode f H x) i,shell f H x⟩ (f.val i x) :=
  pack_at f H _ x i hi (radius_le f _ x i hi)

theorem complete_at (E : PTm 3) (H r p w i : PTm n) (hw : Γ ⊢[PRAAx] lt w (capacity H r))
    (hr : Γ ⊢[PRAAx] le one r) (he : Γ ⊢[PRAAx] le one (inst3 E w r p))
    (hi : Γ ⊢[PRAAx] lt i (two*H)) (h : Γ ⊢[PRAAx] ad (first r w i) r ≐ r) :
    Γ ⊢[PRAAx] lt (index E H r p w) (size E H r p) ⋏ (word E H r p (index E H r p w) ≐ w) := by
  refine .orE (lt_or_le i H) (complete hw.wk hr.wk he.wk Prf.hyp0 (.orI₁ h.wk)) ?_
  ipra_branch ge
  have right := Order.monus_lt_of_le_of_lt_add (q := H) ge
    (lt_congr (.eqRefl i) (by ipra_ring) hi.wk)
  refine complete hw.wk hr.wk he.wk right (.orI₂ ?_)
  unfold second
  ipra_rw [(eq_add_of_le ge).eqSymm] using [ad,subst_first]
  exact h.wk

theorem position_spec (E : PTm 3) (f : ZB) (H p x : PTm n)
    (hr : Γ ⊢[PRAAx] le one (shell f H x))
    (he : Γ ⊢[PRAAx] le one (inst3 E (encode f H x) (shell f H x) p)) :
    Γ ⊢[PRAAx] lt (position E f H p x) (size E H (shell f H x) p) ⋏
      (word E H (shell f H x) p (position E f H p x) ≐ encode f H x) := by
  have h := radius_spec f (two*H) x (radius_nonempty f _ x hr)
  exact complete_at E H _ p _ _ (pack_lt f H _ x) hr he h.andE₁
    (pack_extreme f H _ x _ h.andE₁ h.andE₂)

#print axioms encode_at
#print axioms complete_at
#print axioms position_spec

end LeanProofs.IPRA.Combinatorics.SignedBoxShell
