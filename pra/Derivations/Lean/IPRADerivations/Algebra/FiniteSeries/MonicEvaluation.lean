import IPRADerivations.Algebra.FiniteSeries.MonicCoefficients
import IPRADerivations.Algebra.FiniteSeries.PackedBasis
import IPRADerivations.Algebra.FiniteAlgebra.ResidueBasis

/-! # Evaluate a monic power basis in a coefficient algebra

Reading a single power does not require a monic target. With a monic
source, evaluation at its own generator reduces the coordinates. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries.MonicCoefficients

open_ipra
open Coefficients
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Algebra.FiniteAlgebra (basis_sum basis_sum_at basisSumBody)
open LeanProofs.IPRA.Algebra.FiniteAlgebra.MonicBasis (basis subst_basis)
open HeckeColengthMonicUnitReading (power_digit)
open HeckeColengthSelectedDeterminant (residue_word_vector_at)

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem monic_eval_basis (q J r s X F i : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hJ : Γ ⊢[PRAAx] le one J) (hr : Γ ⊢[PRAAx] lt r (pw q J))
    (hi : Γ ⊢[PRAAx] lt i F) :
    Γ ⊢[PRAAx] packedEval q J r s X F (basis q F i) ≐ coeffPower q J r s X i := by
  refine packed_eval_basis _ _ _ _ _ _ _ _ hq hJ hr hi ?_
  ipra_enter [hj] with [hq] using [subst_basis]
  ipra_scope j sh Δ shifting [q,F,i]
  exact (residue_word_vector_at q' F' (pw q' i') j hj).eqTrans (power_digit q' i' j hq)

variable [MonicCoefficients]

theorem monic_eval_unit (q F R S J r s X : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hJ : Γ ⊢[PRAAx] le one J) (hr : Γ ⊢[PRAAx] lt r (pw q J)) :
    Γ ⊢[PRAAx] packedEval q J r s X F (coeffUnit q F R S) ≐ coeffUnit q J r s :=
  (monic_eval_congr _ _ _ _ _ _ (unit_basis _ _ _ _ hq hF hR)).eqTrans
    ((monic_eval_basis _ _ _ _ _ _ _ hq hJ hr hF).eqTrans (coeff_power_zero _ _ _ _ _))

theorem monic_eval_generator (q F R S J r s X i : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le two F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hJ : Γ ⊢[PRAAx] le one J) (hr : Γ ⊢[PRAAx] lt r (pw q J)) (hi : Γ ⊢[PRAAx] lt i F) :
    Γ ⊢[PRAAx] packedEval q J r s X F (coeffPower q F R S (basis q F one) i) ≐ coeffPower q J r s X i :=
  (monic_eval_congr _ _ _ _ _ _ (generator_power _ _ _ _ _ hq hF hR hi)).eqTrans
    (monic_eval_basis _ _ _ _ _ _ _ hq hJ hr hi)

omit [ModularCoefficients] in
theorem monic_eval_self [CoordinateCoefficients] (q F R S A : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le two F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    Γ ⊢[PRAAx] packedEval q F R S (basis q F one) F A ≐ coeffScale q F one A := by
  refine Prf.eqTrans (fold_congr packedEvalTerm basisSumBody q F F _ (pairT q (pairT F A)) ?_) ?_
  · ipra_enter [hj] with [hq,hF,hR] using [subst_crossData,subst_basis,pw]
    refine (monic_eval_term _ _ _ _ _ _ _).eqTrans (Prf.eqTrans ?_ (basis_sum_at _ _ _ _).eqSymm)
    unfold HeckeColengthResidueSums.scalarVector
    rw [← CoordinateCoefficients.coordinate_scale]
    exact scalar_right_congr _ _ _ (generator_power _ _ _ _ _ hq hF hR hj)
  · rw [CoordinateCoefficients.coordinate_sum, CoordinateCoefficients.coordinate_scale]
    exact basis_sum q F A hq

#print axioms monic_eval_basis
#print axioms monic_eval_unit
#print axioms monic_eval_generator
#print axioms monic_eval_self

end LeanProofs.IPRA.Algebra.FiniteSeries.MonicCoefficients
