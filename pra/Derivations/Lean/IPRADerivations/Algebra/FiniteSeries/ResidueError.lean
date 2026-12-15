import IPRADerivations.Algebra.FiniteSeries.CoefficientSubtraction
import IPRADerivations.Algebra.FiniteSeries.CoordinateCoefficients
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.VectorAnnihilator

/-! Recover the error term in A = B + p V from equality after scaling
by the complementary factor of the modulus. The comparison is a single
equation, so it can serve as the invariant of quantifier-free induction. -/

set_option autoImplicit false
set_option maxHeartbeats 950000

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.DiophantineNumberTheory.LinearCongruence (solveVector subst_solveVector)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)} {q F p t : PTm n}

def residueError (q F p A B : PTm n) :=
  solveVector q F p (coeffAdd q F A (coeffScale q F (pred q) B))
omit [Coefficients] in
ipra_subst residueError [subst_solveVector,subst_coeffAdd,subst_coeffScale]

theorem scale_interchange (q F a b A : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] coeffScale q F a (coeffScale q F b A) ≐ coeffScale q F b (coeffScale q F a A) := by
  refine (scale_mul _ _ _ _ _ hq).eqTrans (Prf.eqTrans ?_ (scale_mul _ _ _ _ _ hq).eqSymm)
  ipra_rw [mul_comm a b] using [subst_coeffScale]

variable [ModularCoefficients]

theorem scale_difference_zero (A B : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (eq : Γ ⊢[PRAAx] coeffScale q F t A ≐ coeffScale q F t B) :
    Γ ⊢[PRAAx] coeffScale q F t (coeffAdd q F A (coeffScale q F (pred q) B)) ≐ coeffZero q F := by
  refine (scalar_sum_vec _ _ _ _ _ hq).eqTrans ?_
  refine (sum_congr _ _ eq (scale_interchange _ _ _ _ _ hq)).eqTrans ?_
  refine coeff_add_inverse _ _ _ hq ?_
  refine (scale_mul _ _ _ _ _ hq).eqTrans ?_
  ipra_rw [one_mul] using [subst_coeffScale]

variable [CoordinateCoefficients]

theorem residue_error (A B : PTm n)
    (ht : Γ ⊢[PRAAx] le one t) (hp : Γ ⊢[PRAAx] le one p)
    (split : Γ ⊢[PRAAx] q ≐ t*p)
    (ha : Γ ⊢[PRAAx] coeffScale q F one A ≐ A)
    (hb : Γ ⊢[PRAAx] coeffScale q F one B ≐ B)
    (eq : Γ ⊢[PRAAx] coeffScale q F t A ≐ coeffScale q F t B) :
    Γ ⊢[PRAAx] A ≐ coeffAdd q F B (coeffScale q F p (residueError q F p A B)) := by
  let X := coeffAdd q F A (coeffScale q F (pred q) B)
  have pos := le_congr (.eqRefl _) split.eqSymm (Common.one_le_mul _ _ ht hp)
  have z := (scale_difference_zero A B pos eq).eqTrans
    (ModularCoefficients.coeff_scale_dvd q F zero X pos (rem_zero _)).eqSymm
  have fixed : Γ ⊢[PRAAx] coeffScale q F one X ≐ X :=
    (scalar_sum_vec _ _ _ _ _ pos).eqTrans (sum_congr _ _ ha
      ((scale_interchange _ _ _ _ _ pos).eqTrans (scalar_right_congr _ _ _ hb)))
  have solved : Γ ⊢[PRAAx] coeffScale q F p (residueError q F p A B) ≐ X := by
    refine Prf.eqTrans ?_ fixed
    change Γ ⊢[PRAAx] coeffScale q F t X ≐ coeffScale q F zero X at z
    rw [CoordinateCoefficients.coordinate_scale,CoordinateCoefficients.coordinate_scale] at z ⊢
    exact AnalyticNumberTheory.ModularArithmetic.solve_annihilated_vector F X ht hp split z
  exact ((add_comm_vec _ _ _ _).eqTrans (coeff_add_of_sub _ _ _ _ _ pos hb ha solved)).eqSymm

#print axioms scale_interchange
#print axioms scale_difference_zero
#print axioms residue_error

end LeanProofs.IPRA.Algebra.FiniteSeries
