import IPRADerivations.Combinatorics.WeightedTests.MatrixFirstLine
import IPRADerivations.Combinatorics.WeightedTests.MatrixSplitFrame

/-! # A split frame for an action with an identity row

An action and the relative-index bound suffice. Recover the dual
action, then change its initial frame while leaving its transport
matrix and the adjoint identity unchanged. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 32000

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.Slots

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {A E : PTm 2} {q d f z j i r N : PTm n}

variable {p L : PTm 2} {G u R x : PTm n}

def dualFrame (A : PTm 2) := seedRows (dualRows A) splitFrame

structure FrameLaws (Γ : List (Fm PTm n)) (p A : PTm 2) (G q d f u z : PTm n) : Prop where
  identity : Γ ⊢[PRAAx] neutral A q d f (space q d z)
  dualIdentity : Γ ⊢[PRAAx] neutral (dualRows A) q d f (space q d z)
  action : Γ ⊢[PRAAx] transports p A A G q d f u (space q d z)
  dual : Γ ⊢[PRAAx] transports p (dualFrame A) (dualRows A) G q d f u (space q d z)
  adjoint : Γ ⊢[PRAAx] adjointOn A (dualRows A) G q d f (space q d z)

theorem frame_laws (hq : Γ ⊢[PRAAx] le two q) (hG : Γ ⊢[PRAAx] le one G)
    (range : Γ ⊢[PRAAx] relativeRange p G u) (id : Γ ⊢[PRAAx] neutral A q d f (space q d z))
    (tr : Γ ⊢[PRAAx] transports p A A G q d f u (space q d z)) :
    FrameLaws Γ p A G q d f u z := by
  have both := regular_transports hq range id tr
  exact ⟨id, dual_neutral hq hG id both.andE₂, tr,
    seed_transports splitFrame (le_trans Common.one_le_two hq) both.andE₁, both.andE₂⟩

theorem FrameLaws.isotropic (laws : FrameLaws Γ p A G q d f u (pairT z (pairT r N)))
    (hq : Γ ⊢[PRAAx] le two q) (hr : Γ ⊢[PRAAx] le one r)
    (hd : Γ ⊢[PRAAx] le one d) (hj : Γ ⊢[PRAAx] lt j f) :
    Γ ⊢[PRAAx] value A (dualFrame A) q d zero zero j (space q d (pairT z (pairT r N))) one one ≐ zero :=
  splitFrame_pair hq hr hd laws.identity laws.dualIdentity hj

theorem FrameLaws.zero_list (laws : FrameLaws Γ p A G q d f u (pairT z (pairT r N)))
    (hq : Γ ⊢[PRAAx] le two q) (hr : Γ ⊢[PRAAx] le one r) (hd : Γ ⊢[PRAAx] le one d)
    (hG : Γ ⊢[PRAAx] le one G) (hj : Γ ⊢[PRAAx] lt j f)
    (lines : Γ ⊢[PRAAx] inverseLines p A L q d u j (pairT z (pairT r N)) R G x) :
    Γ ⊢[PRAAx] zeroList A (dualFrame A) L q d j (pairT z (pairT r N)) R G x :=
  zeroList_of_inverse_lines hq hd laws.identity laws.action laws.adjoint laws.dual hG hj
    (laws.isotropic hq hr hd hj) lines

#print axioms frame_laws
#print axioms FrameLaws.zero_list

end LeanProofs.IPRA.Combinatorics.WeightedTests.Slots
