import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPack
import IPRADerivations.Algebra.FiniteAlgebra.Monic.PacketEquality

/-! The residue vector decoder is a right inverse to packing on every
bounded word, including zero. -/

set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 4200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open HeckeColengthMonicResidueRepack (packResidueVector)
open HeckeColengthSelectedDeterminant (residueWordVector)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem pack_decode (p D w : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hw : Γ ⊢[PRAAx] lt w (pw p D)) :
    Γ ⊢[PRAAx] packResidueVector p D (residueWordVector p D w) ≐ w :=
  LeanProofs.IPRA.Algebra.FiniteAlgebra.pack_bounded_word p D w (le_trans Common.one_le_two hp.andE₁) hw

#print axioms pack_decode

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
