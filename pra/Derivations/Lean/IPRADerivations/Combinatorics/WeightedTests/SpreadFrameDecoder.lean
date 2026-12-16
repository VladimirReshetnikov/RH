import IPRADerivations.Foundations.FiniteKeyLookup
import IPRADerivations.Combinatorics.WeightedTests.SpreadFrameKeys

/-! # Recover a row from a reference index, a mark and two frames

Search only the actual table. Separation of keys suffices for the
search to return the source row. No decision about unused keys is needed. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 9100

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers

open_ipra

open LeanProofs.IPRA.Foundations.FiniteKeyLookup (lookup subst_lookup hit)

namespace FrameCode

variable {n : ℕ} {Γ : List (Fm PTm n)} {C : FrameCode}
variable {N M x y i j h R U b r f : PTm n}
variable {tag d : PTm 2} {S : Reference}

def decoder (C : FrameCode) : PTm 2 :=
  let tail := sndT (var 1)
  let rest := sndT tail
  let z := sndT rest
  let a := pairT (var 0) (pairT (fstT (var 1)) (pairT (fstT tail) (fstT rest)))
  lookup C.key (fstT z) (sndT z) a

theorem decoder_at (C : FrameCode) (N x h a u v : PTm n) :
    Γ ⊢[PRAAx] inst2 C.decoder a (pairT u (pairT v (pairT h (pairT N x)))) ≐
      lookup C.key N x (pairT a (pairT u (pairT v h))) := by
  ipra_eval [decoder,subst_lookup]

theorem decode (sep : Γ ⊢[PRAAx] C.separates N x) (hi : Γ ⊢[PRAAx] lt i N)
    (e : Γ ⊢[PRAAx] inst2 C.project i x ≐ h) :
    Γ ⊢[PRAAx] inst2 C.decoder (inst2 C.mark i x)
      (pairT (inst2 C.first i x) (pairT (inst2 C.second i x) (pairT h (pairT N x)))) ≐ i := by
  have a : Γ ⊢[PRAAx] inst2 C.key i x ≐
      pairT (inst2 C.mark i x) (pairT (inst2 C.first i x) (pairT (inst2 C.second i x) h)) := by
    rw [key_at]
    ipra_rw [e]
  have found := hit hi a
  exact (decoder_at _ _ _ _ _ _ _).eqTrans
    (unique sep found.andE₁ hi (found.andE₂.eqTrans a.eqSymm))

theorem address_of_fits (sep : Γ ⊢[PRAAx] C.separates N x) (hi : Γ ⊢[PRAAx] lt i N)
    (e : Γ ⊢[PRAAx] inst2 C.project i x ≐ h) (size : Γ ⊢[PRAAx] C.fits i x R U) :
    Γ ⊢[PRAAx] address C.decoder R U h (pairT N x) i :=
  address_of_triple size.andE₁ size.andE₂.andE₁ size.andE₂.andE₂ (decode sep hi e)

#print axioms decode
#print axioms address_of_fits

end FrameCode
end LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers
