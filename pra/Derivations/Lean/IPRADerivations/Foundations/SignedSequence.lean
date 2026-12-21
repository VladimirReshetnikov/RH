import IPRADerivations.Foundations.MasterCertificate
import IPRADerivations.Core.Integers

/-! # Reading signed entries from a sequence of pairs

An entry `(p, q)` represents the integer `p - q`. Different pairs
can represent the same integer, so decoding gives a signed equality.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.SignedSequence

open_ipra
open MasterCertificate (entry)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def signed (V i : PTm n) : ZT n := ⟨fstT (entry V i), sndT (entry V i)⟩

theorem of_entry {V i : PTm n} (a : ZT n)
    (h : Γ ⊢[PRAAx] entry V i ≐ pairT a.pos a.neg) :
    Γ ⊢[PRAAx] ZT.eq (signed V i) a :=
  congrAdd h.fstE h.sndE.eqSymm

#print axioms of_entry

end LeanProofs.IPRA.Foundations.SignedSequence
