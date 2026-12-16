import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameSecondAnchor

/-! # A common representative for the first five frame colors -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalLatticeBox.FrameWords

open_ipra
open LeanProofs.IPRA.Foundations
open LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers
open FrameColors (mask mask_at args subst_args)

variable {q : ℕ} {Γ : List (Fm PTm q)} {C : FrameWords} {K : PTm 2}
variable {i k x b n j f z : PTm q}

def thirdPrefix (C : FrameWords) : PTm 2 := pairT C.secondPrefix C.colors.short

theorem third_prefix_at (C : FrameWords) (i z : PTm q) :
    inst2 C.thirdPrefix i z = pairT (inst2 C.secondPrefix i z) (inst2 C.colors.short i z) := by
  simp only [thirdPrefix,inst2,subst_pairT]

theorem third_prefix_same (eq : Γ ⊢[PRAAx] C.colors.same i k z) :
    Γ ⊢[PRAAx] inst2 C.thirdPrefix i z ≐ inst2 C.thirdPrefix k z := by
  rw [third_prefix_at,third_prefix_at]
  exact Common.congrPairT (second_prefix_same eq) eq.andE₂.andE₂.andE₂.andE₂.andE₁

def thirdAnchor (C : FrameWords) (K : PTm 2) (N x b n j f i : PTm q) :=
  FilteredKeyLookup.anchor (mask K) C.thirdPrefix N (args x b n j f) i

ipra_subst thirdAnchor [FilteredKeyLookup.subst_anchor,subst_args]

theorem third_anchor_same (N : PTm q)
    (on : Γ ⊢[PRAAx] neg (inst2 K i x ≐ zero)) (yes : Γ ⊢[PRAAx] neg (inst2 K k x ≐ zero))
    (e : Γ ⊢[PRAAx] C.colors.same i k (args x b n j f)) :
    Γ ⊢[PRAAx] C.thirdAnchor K N x b n j f i ≐ C.thirdAnchor K N x b n j f k := by
  refine FilteredKeyLookup.same N ?_ ?_ (third_prefix_same e)
  · ipra_rw [mask_at]
    exact on
  · ipra_rw [mask_at]
    exact yes

#print axioms third_anchor_same

end LeanProofs.IPRA.Analysis.RationalLatticeBox.FrameWords
