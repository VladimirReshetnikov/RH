import IPRADerivations.Algebra.FiniteSeries.QuadraticAction
import IPRADerivations.Algebra.FiniteSeries.ScalarCharacter

/-! Read the quadratic relation at the coefficient precision.
A square equal to −c represents the residue square in the field
defined by X² + (c mod p). -/

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra exports
open Coefficients
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Algebra.FiniteFields.Quadratic (basis_square)
open WordField (valid mul base pos)

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}
  {p q t c : PTm n}

theorem scaled_opposite (F a b A : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hp : Γ ⊢[PRAAx] le one p)
    (split : Γ ⊢[PRAAx] q ≐ t*p) (opp : Γ ⊢[PRAAx] rem (a+b) p ≐ zero) :
    let T := coeffScale q F t
    Γ ⊢[PRAAx] T (coeffScale q F a A) ≐
      T (coeffScale q F (pred q) (coeffScale q F b A)) := by
  let X := coeffScale q F t (coeffScale q F a A)
  let Y := coeffScale q F t (coeffScale q F b A)
  have z : Γ ⊢[PRAAx] coeffAdd q F X Y ≐ coeffZero q F := by
    refine (scalar_sum_vec _ _ _ _ _ hq).eqSymm.eqTrans ?_
    refine (scalar_right_congr _ _ _ (scalar_add_vec _ _ _ _ _ hq).eqSymm).eqTrans ?_
    refine (scaled_residue _ _ _ hq hp split).eqSymm.eqTrans ?_
    ipra_rw [opp] using [subst_coeffScale]
    exact (scalar_right_congr _ _ _ (ModularCoefficients.coeff_scale_dvd _ _ _ _ hq
      (rem_zero _))).eqTrans (scalar_zero_vec _ _ _)
  have fixed (V : PTm n) :
      Γ ⊢[PRAAx] coeffScale q F one (coeffScale q F t V) ≐ coeffScale q F t V := by
    refine (scale_mul _ _ _ _ _ hq).eqTrans ?_
    ipra_rw [one_mul] using [subst_coeffScale]
  exact (coeff_sub_of_add _ _ _ _ _ hq (fixed _) (fixed _) z).eqTrans
    ((zero_scalar _ _ _ _ hq).eqTrans (scale_interchange _ _ _ _ _ hq))

theorem two_digit_square (F R S B : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (split : Γ ⊢[PRAAx] q ≐ t*p) (h : Γ ⊢[PRAAx] valid p two (rem c p))
    (sq : Γ ⊢[PRAAx] coeffMul q F R S B B ≐ coeffScale q F (pred q) (coeffScalar q F R S c)) :
    let E := twoDigit q F p (coeffUnit q F R S) B
    Γ ⊢[PRAAx] coeffScale q F t (E (mul p two (rem c p) p p)) ≐
      coeffScale q F t (coeffMul q F R S B B) := by
  have h₀ := pos h
  have r := Common.pos_of_one_le h₀
  have opp := (AnalyticNumberTheory.GRH.rem_add_congr r
    (.eqRefl (rem (rootOf p (rem c p)) p)) (rem_rem' c r).eqSymm).eqTrans
    (root_add h₀ (rem_lt c p h₀))
  dsimp only
  ipra_rw [basis_square (base h) (rem_lt c p h₀),two_digit_low _ _ _ _ hq h₀ (rem_lt _ p h₀),sq]
    using [subst_twoDigit,subst_coeffScale]
  exact scaled_opposite _ _ _ _ hq h₀ split opp

#print axioms scaled_opposite
#print axioms two_digit_square

end LeanProofs.IPRA.Algebra.FiniteSeries
