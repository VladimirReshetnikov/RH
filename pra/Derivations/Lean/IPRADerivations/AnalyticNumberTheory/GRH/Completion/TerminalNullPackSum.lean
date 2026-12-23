import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPack
import IPRADerivations.Algebra.FiniteFields.Words.PacketArithmetic

/-! Addition commutes with packing the residue coordinates
of the prescribed field. The intermediate vector may be any code
with the required live entries. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 5000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open HeckeColengthMonicResidueRepack (packResidueVector subst_packResidueVector)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthResidueAdd (sumVector)
open Primes (prime)

export LeanProofs.IPRA.Algebra.FiniteFields (pack_added)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Packing the literal packet sum gives the corresponding field sum. -/
theorem pack_sum (p D S X Y : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hD : Γ ⊢[PRAAx] le one D) :
    let P := packet p D S
    Γ ⊢[PRAAx] packResidueVector p D (sumVector (modulus P) (width P) X Y) ≐
      WordField.plus p D (packResidueVector p D X) (packResidueVector p D Y) := by
  intro P
  have f : Γ ⊢[PRAAx] modulus P ≐ p ⋏ width P ≐ D := packet_fields p D S
  have conv : Γ ⊢[PRAAx] sumVector (modulus P) (width P) X Y ≐ sumVector p D X Y := by
    ipra_congr (sumVector (var 0) (var 1) (var 2) (var 3) : PTm 4)
      with [f.andE₁,f.andE₂,.eqRefl X,.eqRefl Y]
  ipra_rw [conv] using [subst_packResidueVector]
  exact LeanProofs.IPRA.Algebra.FiniteFields.pack_sum_vector p D X Y
    (WordField.pos (WordField.first_valid hp hD))

#print axioms pack_added
#print axioms pack_sum

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
