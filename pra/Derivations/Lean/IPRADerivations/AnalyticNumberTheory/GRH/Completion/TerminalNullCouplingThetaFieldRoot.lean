import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaFieldSeparation
import IPRADerivations.Algebra.FiniteFields.Words.OrderRoot
import IPRADerivations.Algebra.FiniteSeries.WordFieldRoot

/-! Construct the root required by the Fourier resolution.

The order computation is performed in WordField. Pass the resulting
word through fieldCode and transport each nontrivial power separately. -/

set_option autoImplicit false
set_option maxHeartbeats 1750000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open Primes (prime)
open HeckeColengthIrreducibleSearch (firstMonicIrreducibleWord subst_firstMonicIrreducibleWord)
open WordField (size member order orderRoot subst_orderRoot)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem field_code_separated (p F S x m : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F)
    (mem : Γ ⊢[PRAAx] member p F x)
    (ord : Γ ⊢[PRAAx] order p F (firstMonicIrreducibleWord p F) x ≐ m) :
    Γ ⊢[PRAAx] separatedPowers p F (polynomial p F) S (fieldCode p F S x) m :=
  WordPacket.field_code_separated S x m (WordField.first_valid hp hF) (field_relation p F hp hF) mem ord

def fieldRoot (p F S m : PTm n) :=
  fieldCode p F S (orderRoot p F (firstMonicIrreducibleWord p F) m)
ipra_subst fieldRoot [subst_fieldCode,subst_orderRoot,subst_firstMonicIrreducibleWord]

theorem field_root (p F S m : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F)
    (hm : Γ ⊢[PRAAx] le one m) (hd : Γ ⊢[PRAAx] dvd m (size p F)) :
    Γ ⊢[PRAAx] separatedPowers p F (polynomial p F) S (fieldRoot p F S m) m :=
  WordPacket.field_root S m (WordField.first_valid hp hF) (field_relation p F hp hF) hm hd

#print axioms field_code_separated
#print axioms field_root

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
