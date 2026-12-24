import IPRADerivations.Analysis.LinearAlgebra.Local.RationalStabilizerScore
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalOrderIdeal

/-! # A stabilizer of least lattice index

The class of the order ensures that the search has an admissible
entry. The chosen score is at most that of every active entry. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.AdmissibleMinimum (choose_spec choose_minimal)
open LeanProofs.IPRA.Foundations.BoundedFormulas (clash)
open RationalIntegralAdjugate (weight)

variable {Γ : List (Fm PTm 1)} {E e d D j : PTm 1}

private theorem active_of_hit (hit : Γ ⊢[PRAAx] classBit E e d D j ≐ one) :
    Γ ⊢[PRAAx] neg (inst2 (stabilizerActive E e d D) j (var 0) ≐ zero) := by
  rw [stabilizerActive_at]
  exact .impI (clash _ Prf.hyp0 hit.wk)

theorem stabilizer_minimum (ord : Γ ⊢[PRAAx] orderData E e d D) :
    Γ ⊢[PRAAx] classBit E e d D (stabilizerIndex E e d D) ≐ one := by
  ipra_rcases class_list ord (order_ideal ord) as ⟨lt,hit,_⟩
  have nz := (choose_spec (stabilizerScore E d D) (stabilizerActive E e d D)
    lt (active_of_hit hit)).andE₂
  rw [stabilizerActive_at] at nz
  ipra_rcases classBit_cases E e d D (stabilizerIndex E e d D) as off | on with [nz]
  · exact .botE _ (nz.impE off)
  · exact on

theorem stabilizer_minimal (ord : Γ ⊢[PRAAx] orderData E e d D)
    (hit : Γ ⊢[PRAAx] classBit E e d D j ≐ one) :
    let A := classBasis d D (stabilizerIndex E e d D)
    let C := classDenominator d D
    Γ ⊢[PRAAx] le (weight (stage E A d C d) d)
      (weight (stage E (classBasis d D j) d C d) d) := by
  ipra_rcases class_list ord (order_ideal ord) as ⟨lt,start,_⟩
  have h := choose_minimal (stabilizerScore E d D) (stabilizerActive E e d D)
    lt (active_of_hit start) (class_entry ord hit).andE₁ (active_of_hit hit)
  rw [stabilizerScore_at,stabilizerScore_at] at h
  exact h

#print axioms stabilizer_minimum
#print axioms stabilizer_minimal

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
