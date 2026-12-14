import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaFieldSeparation
import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.FiniteField.OrderRoot

/-! Construct the root required by the Fourier resolution.

The order computation is performed in WordField. Pass the resulting
word through fieldCode and transport each nontrivial power separately. -/

set_option autoImplicit false
set_option maxHeartbeats 1750000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open Primes (prime)
open Fermat (subst_prime)
open HeckeColengthIrreducibleSearch (firstMonicIrreducibleWord subst_firstMonicIrreducibleWord)
open HeckeColengthMonicResidueRepack (packResidueVector subst_packResidueVector)
open HeckeColengthResidueAdd (sumVector subst_sumVector)
open HeckeColengthResidueSums (scalarVector subst_scalarVector)
open HeckeColengthSelectedDeterminant (residueWordVector)
open TerminalRowMultiplicity (subst_digitRows)
open LeanProofs.IPRA.Algebra.FiniteSeries (coeff_unit_one separatedFromOne subst_separatedFromOne separatedPowers subst_separatedPowers)
open WordField (size subst_size member subst_member order subst_order orderRoot subst_orderRoot)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem field_code_separated (p F S x m : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F)
    (mem : Γ ⊢[PRAAx] member p F x)
    (ord : Γ ⊢[PRAAx] order p F (firstMonicIrreducibleWord p F) x ≐ m) :
    Γ ⊢[PRAAx] separatedPowers p F (polynomial p F) S (fieldCode p F S x) m := by
  have valid := WordField.first_valid hp hF
  have eq := (WordField.cycle valid mem).andE₂
  ipra_rw [ord] at eq using [WordField.subst_power]
  unfold separatedPowers
  refine .andI (field_code_period _ _ _ _ _ hp hF mem.andE₁ eq) ?_
  ipra_enter [small,ne] with [hp,hF,mem,ord] using [subst_prime,subst_member,subst_order,
    subst_firstMonicIrreducibleWord,subst_fieldCode,subst_polynomial]
  ipra_scope k sh Δ shifting [p,F,S,x]
  have hmem := WordField.power_mem (WordField.first_valid hp hF) mem k
  exact field_separated _ _ _ _ _ hp hF (field_code_power p' F' S' x' k hp hF mem.andE₁) hmem
    (WordField.proper_power ord small ne)

def fieldRoot (p F S m : PTm n) :=
  fieldCode p F S (orderRoot p F (firstMonicIrreducibleWord p F) m)
ipra_subst fieldRoot [subst_fieldCode,subst_orderRoot,subst_firstMonicIrreducibleWord]

theorem field_root (p F S m : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F)
    (hm : Γ ⊢[PRAAx] le one m) (hd : Γ ⊢[PRAAx] dvd m (size p F)) :
    Γ ⊢[PRAAx] separatedPowers p F (polynomial p F) S (fieldRoot p F S m) m := by
  have x := WordField.order_root (WordField.first_valid hp hF) hm hd
  exact field_code_separated _ _ _ _ _ hp hF x.andE₁ x.andE₂

#print axioms field_code_separated
#print axioms field_root

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
