import IPRADerivations.Algebra.FiniteSeries.CoordinateCoefficients
import IPRADerivations.Algebra.FiniteSeries.CoefficientPeriodic
import IPRADerivations.Algebra.FiniteSeries.HenselNewtonLift
import IPRADerivations.DiophantineNumberTheory.ModularCertificate
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.VectorScaling

/-! # Sums of coefficient vectors without normalization hypotheses

A coefficient vector need not be reduced modulo `q`; `coeffScale q F one A` is
its reduced form. The laws of addition that mention the reduced form are
usually stated with a hypothesis `coeffScale q F one A ≐ A`. Here they are
proved with no such hypothesis:

* `coeff_add_one_scaled`: `(1·A) + B = A + B`;
* `coeff_zero_add_any`: `0 + A = 1·A`;
* `coeff_add_inverse_any`: `A + (q − 1)·A = 0`;
* `coeff_add_reduced_any`: `1·(A + B) = A + B`. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (packed_vectors_eq_of_entries)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic (scalarVector subst_scalarVector scalar_vector_at)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthResidueAdd (sumVector subst_sumVector sum_vector_at)
open LeanProofs.IPRA.DiophantineNumberTheory.ModularCertificate (rem_add_congr)

variable [Coefficients] [CoordinateCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}

/-- Addition does not see the normalization of its first argument. -/
theorem coeff_add_one_scaled (q F A B : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] coeffAdd q F (coeffScale q F one A) B ≐ coeffAdd q F A B := by
  simp only [CoordinateCoefficients.coordinate_add, CoordinateCoefficients.coordinate_scale]
  refine packed_vectors_eq_of_entries F _ _ ⟨_,_,rfl⟩ ⟨_,_,rfl⟩ ?_
  ipra_enter [hl] with [hq] using [subst_sumVector,subst_scalarVector]
  have hM := Common.pos_of_one_le hq
  refine (sum_vector_at _ _ _ _ _ hl).eqTrans (Prf.eqTrans ?_ (sum_vector_at _ _ _ _ _ hl).eqSymm)
  exact rem_add_congr hM
    ((congrAp2 remF (scalar_vector_at _ _ _ _ _ hl) (.eqRefl _)).eqTrans
      ((Division.rem_idempotent hM).eqTrans (congrAp2 remF (one_mul _) (.eqRefl _))))
    (.eqRefl _)

/-- `0 + A` is the normalization of `A`. -/
theorem coeff_zero_add_any (q F A : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] coeffAdd q F (coeffZero q F) A ≐ coeffScale q F one A :=
  (add_comm_vec q F _ A).eqTrans ((coeff_add_one_scaled q F A _ hq).eqSymm.eqTrans
    ((add_comm_vec q F _ _).eqTrans (zero_scalar q F one A hq)))

/-- A sum is a reduced vector, with no hypothesis on the summands. -/
theorem coeff_add_reduced_any (q F A B : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] coeffScale q F one (coeffAdd q F A B) ≐ coeffAdd q F A B := by
  refine (scalar_sum_vec q F one A B hq).eqTrans ?_
  refine (coeff_add_one_scaled q F A _ hq).eqTrans ?_
  exact (add_comm_vec q F A _).eqTrans ((coeff_add_one_scaled q F B A hq).eqTrans (add_comm_vec q F B A))

variable [ModularCoefficients]

/-- `A + (p − 1)A = 0`, with no normalization hypothesis on `A`. -/
theorem coeff_add_inverse_any (p F Z : PTm n) (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] coeffAdd p F Z (coeffScale p F (pred p) Z) ≐ coeffZero p F := by
  have inv := coeff_add_inverse p F (coeffScale p F one Z) hp (coeff_scale_one_scale p F one Z hp)
  have sc : Γ ⊢[PRAAx] coeffScale p F (pred p) (coeffScale p F one Z) ≐ coeffScale p F (pred p) Z := by
    refine (scale_mul p F (pred p) one Z hp).eqTrans ?_
    ipra_rw [Common.mul_one_right] using [subst_coeffScale]
  exact (coeff_add_one_scaled p F Z _ hp).eqSymm.eqTrans ((sum_congr p F (.eqRefl _) sc.eqSymm).eqTrans inv)

#print axioms coeff_add_one_scaled
#print axioms coeff_zero_add_any
#print axioms coeff_add_inverse_any
#print axioms coeff_add_reduced_any

end LeanProofs.IPRA.Algebra.FiniteSeries
