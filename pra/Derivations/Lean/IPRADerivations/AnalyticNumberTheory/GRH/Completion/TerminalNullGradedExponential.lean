import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullGradedProduct
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalJetExponential

/-! An m-fold coupling term of the exponential. Divide the sum of
the grades, including the common root factor, by W D only once.
The extracted p factors and this quotient cover p^m m!, with the
exact digit surplus and the individual residual grades left over. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7300

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Foundations.SequenceProducts
open LeanProofs.IPRA.Combinatorics.KummerDigits (ds)
open TerminalFillingKronecker (totalDegree)
open TerminalJetExponential (scales rootExponent factorialCost digit_surplus)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def exponentialGrade (p W A m : PTm n) := W*(p+one)*m + totalDegree A m
def exponentialWhole (p W D A m : PTm n) := quo (exponentialGrade p W A m) (W*D)
def exponentialOrder (p W D I A m : PTm n) :=
  exponentialWhole p W D A m + gradedFactors W I A m

ipra_subst exponentialGrade [totalDegree]
ipra_subst exponentialWhole
ipra_subst exponentialOrder

theorem graded_surplus (p W D I C A m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (scale : Γ ⊢[PRAAx] scales p D I C) (hI : Γ ⊢[PRAAx] le I D) :
    Γ ⊢[PRAAx] exponentialGrade p W A m + (W*D) * gradedFactors W I A m ≐
      (W*D) * factorialCost p m + (W*C * ds p m + gradedShifts W D I A m) := by
  have e := digit_surplus p D I C m hp scale
  unfold rootExponent at e
  unfold exponentialGrade
  ipra_lc natEq (graded_product_shift W D I A m hI) + 𝔞 W * natEq e

theorem graded_exponential_cover (p W D I C A m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hW : Γ ⊢[PRAAx] le one W) (scale : Γ ⊢[PRAAx] scales p D I C)
    (hI : Γ ⊢[PRAAx] le I D) :
    Γ ⊢[PRAAx] le (factorialCost p m) (exponentialOrder p W D I A m) := by
  have pos := Common.pos_of_one_le (Common.one_le_mul _ _ hW scale.andE₁)
  have le := le_of_eq_add (graded_surplus p W D I C A m hp scale hI)
  exact le_congr (.eqRefl _) (Division.div_mod_add_mul pos).andE₁
    (Division.le_quo_of_mul_le pos le)

theorem graded_numerator (p W D I A Z m : PTm n)
    (h : Γ ⊢[PRAAx] gradedList p W D I A Z m) :
    Γ ⊢[PRAAx] pw p (exponentialWhole p W D A m) * entryProduct Z m ≐
      pw p (exponentialOrder p W D I A m) * gradeOutput p W I A Z m := by
  unfold exponentialOrder
  ipra_rw [graded_product p W D I A Z m h,pw_add]
  ipra_ring

#print axioms graded_surplus
#print axioms graded_exponential_cover
#print axioms graded_numerator

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
