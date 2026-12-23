import IPRADerivations.Algebra.FiniteFields.Annihilators.Existence
import IPRADerivations.Algebra.FiniteFields.Words.OrderRoot
import IPRADerivations.Algebra.FiniteFields.Words.PackedImageAction
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.OppositeOrderSquare
import IPRADerivations.Core.PredecessorBounds

/-! # Image transfer at the order of −p modulo D

The field polynomial is chosen by bounded search. The dyadic condition
determines a square norm and the totient bounds the clearing exponent.
The same field admits an explicit root of order D. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 8500

namespace LeanProofs.IPRA.Algebra.FiniteFields

open_ipra
open LeanProofs.IPRA.Algebra.FiniteAlgebra (residueIter)
open LeanProofs.IPRA.AnalyticNumberTheory
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthIrreducibleSearch
  (firstMonicIrreducibleWord)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic (scalarVector)
open OppositeOrder (order dyadic_even square_norm dvd_norm_sub_one)
open Totient (phi)

variable {k : ℕ} {Γ : List (Fm PTm k)} {p D j i r h : PTm k}

theorem opposite_field (D : PTm k) (hp : Γ ⊢[PRAAx] Primes.prime p) :
    let f := order p D
    Γ ⊢[PRAAx] WordField.valid p f (firstMonicIrreducibleWord p f) :=
  WordField.first_valid (d := order p D) hp (Common.one_le_succ _)

theorem opposite_root (hp : Γ ⊢[PRAAx] Primes.prime p) (hD : Γ ⊢[PRAAx] le one D)
    (cop : Γ ⊢[PRAAx] gcd p D ≐ one) (even : Γ ⊢[PRAAx] dvd two (order p D)) :
    let f := order p D
    let H := firstMonicIrreducibleWord p f
    let u := WordField.orderRoot p f H D
    Γ ⊢[PRAAx] WordField.member p f u ⋏ WordField.order p f H u ≐ D :=
  WordField.order_root (opposite_field D hp) hD
    (dvd_norm_sub_one (le_trans Common.one_le_two hp.andE₁) hD cop even)

theorem image_action_dyadic (n A K P w c V : PTm k)
    (hp : Γ ⊢[PRAAx] Primes.prime p) (nd : Γ ⊢[PRAAx] neg (dvd p D))
    (hD : Γ ⊢[PRAAx] le one D) (small : Γ ⊢[PRAAx] neg (dvd (pw two j) (p+one)))
    (large : Γ ⊢[PRAAx] dvd (pw two j) D) (hi : Γ ⊢[PRAAx] le i r) (hr : Γ ⊢[PRAAx] lt r h) :
    let f := order p D
    let H := firstMonicIrreducibleWord p f
    let b := quo f two
    let z := pw p b
    let μ := phi D*r*pred h
    let M := pw p K
    Γ ⊢[PRAAx] imageAction p f H z n h A μ b (pred h) i M P w c V ≐
      scalarVector M w (pw p μ)
        (scalarVector M w (sourceImages p f H z n h A i) (residueIter M P w c i V)) := by
  intro f H b z μ M
  have cop := gcd_prime hp nd
  have sq := square_norm hD cop (dyadic_even hD cop small large)
  have hh := Common.pos_of_one_le (le_trans (Common.one_le_succ r) hr)
  exact image_action_box n A P w c V (opposite_field D hp) (.eqRefl z) sq.andE₁ hh hi
    (Common.le_pred_of_lt hr) sq.andE₂ (pw_one_le (le_trans Common.one_le_two hp.andE₁) K)

#print axioms opposite_field
#print axioms opposite_root
#print axioms image_action_dyadic

end LeanProofs.IPRA.Algebra.FiniteFields
