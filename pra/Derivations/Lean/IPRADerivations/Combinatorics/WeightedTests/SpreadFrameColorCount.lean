import IPRADerivations.Foundations.FilteredInjection
import IPRADerivations.Combinatorics.WeightedTests.SpreadFrameColorKeys
import IPRADerivations.Combinatorics.WeightedTests.SpreadFrameList

/-! # Count individual terms by their six colors

Only retained terms need bounded coordinates and only pairs of retained
terms with the same coordinates need to be identified. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 9100

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers

open_ipra

open LeanProofs.IPRA.Foundations
open FrameList (capacity subst_capacity)

open FilteredEnumeration

namespace FrameColors

variable {q : ℕ} {Γ : List (Fm PTm q)} {C : FrameColors}
variable {N x b n j f i k a h : PTm q} {K : PTm 2}

theorem bounded (ok : Γ ⊢[PRAAx] C.valid K N x b n j f) :
    Γ ⊢[PRAAx] boundedKeys (mask K) C.key N (capacity b n j f) (args x b n j f) := by
  unfold boundedKeys
  ipra_enter [hi,on] with [ok] using [subst_valid,subst_args,subst_capacity]
  ipra_rw [mask_at] at on
  ipra_rw [key_at]
  exact pack_lt (valid_at ok hi on)

theorem distinct (ok : Γ ⊢[PRAAx] C.valid K N x b n j f)
    (sep : Γ ⊢[PRAAx] C.separates K N x) :
    Γ ⊢[PRAAx] distinctKeys (mask K) C.key N (args x b n j f) := by
  unfold distinctKeys
  ipra_enter [hi,on] with [ok,sep] using [subst_valid,subst_separates,subst_args,subst_distinctFrom]
  unfold distinctFrom
  ipra_enter [hk,yes,e] with [hi,on,ok,sep] using [subst_valid,subst_separates,subst_args]
  ipra_rw [mask_at] at on
  ipra_rw [mask_at] at yes
  ipra_rw [key_at,key_at] at e
  exact unique sep hi on hk yes (unpack (valid_at ok hi on) (valid_at ok hk yes) e)

theorem rank_le (ok : Γ ⊢[PRAAx] C.valid K N x b n j f)
    (sep : Γ ⊢[PRAAx] C.separates K N x) :
    Γ ⊢[PRAAx] le (rank K N x) (capacity b n j f) :=
  le_congr (rank_mask K N x b n j f) (.eqRefl _) (rank_bound (bounded ok) (distinct ok sep))

theorem single_count {F : FrameList} (hb : Γ ⊢[PRAAx] le one b) (hn : Γ ⊢[PRAAx] le one n)
    (ok : Γ ⊢[PRAAx] C.valid F.keep N (FrameList.context a h x) b n j f)
    (sep : Γ ⊢[PRAAx] C.separates F.keep N (FrameList.context a h x)) :
    Γ ⊢[PRAAx] le (F.number N a h x) (pw b (frameExponent n j f)) :=
  le_trans (rank_le ok sep) (FrameList.capacity_le j f hb hn)

#print axioms rank_le
#print axioms single_count

end FrameColors
end LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers
