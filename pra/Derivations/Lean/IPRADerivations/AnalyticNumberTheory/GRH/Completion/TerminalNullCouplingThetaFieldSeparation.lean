import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaFieldCode
import IPRADerivations.Algebra.FiniteFields.Words.Separation
import IPRADerivations.Algebra.FiniteSeries.RootSeparation
import IPRADerivations.Algebra.FiniteSeries.WordFieldSeparation

/-! Transport an explicit finite-field inverse through the coefficient codes.

The input A can be unreduced. Both the witness and the sum on the
right are normalized before we use equality of their packed words. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open Primes (prime)
open HeckeColengthIrreducibleSearch (firstMonicIrreducibleWord)
open HeckeColengthMonicResidueRepack (packResidueVector)
open HeckeColengthResidueAdd (sumVector)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem field_inverse_read (p F S A x y : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F)
    (hx : Γ ⊢[PRAAx] packResidueVector p F A ≐ x) (hy : Γ ⊢[PRAAx] lt y (pw p F))
    (inv : Γ ⊢[PRAAx] y ≐ WordField.plus p F one (WordField.mul p F (firstMonicIrreducibleWord p F) x y)) :
    let D := fieldCode p F S y
    let U := unit (monicPacket p F (polynomial p F) S)
    Γ ⊢[PRAAx] packResidueVector p F D ≐ packResidueVector p F
      (sumVector p F U (monicMul p F (polynomial p F) S A D)) :=
  WordPacket.field_inverse_read S A x y (WordField.first_valid hp hF) (field_relation p F hp hF) hx hy inv

theorem field_separated (p F S A x : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F)
    (hx : Γ ⊢[PRAAx] packResidueVector p F A ≐ x) (mem : Γ ⊢[PRAAx] WordField.member p F x)
    (ne : Γ ⊢[PRAAx] neg (x ≐ one)) :
    Γ ⊢[PRAAx] separatedFromOne p F (polynomial p F) S A :=
  WordPacket.field_separated S A x (WordField.first_valid hp hF) (field_relation p F hp hF) hx mem ne

#print axioms field_inverse_read
#print axioms field_separated

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
