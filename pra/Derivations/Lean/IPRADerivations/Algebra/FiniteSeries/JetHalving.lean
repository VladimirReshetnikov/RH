import IPRADerivations.Algebra.FiniteSeries.CoefficientHalving
import IPRADerivations.Algebra.FiniteSeries.CoordinateCoefficients
import IPRADerivations.Algebra.FiniteSeries.Constants
import IPRADerivations.Algebra.FiniteSeries.Extend
import IPRADerivations.Algebra.FiniteSeries.SumActionScale
import IPRADerivations.Algebra.FiniteAlgebra.ResidueAdditionLaws

/-! # Halving a finite series in packed coordinates

The entrywise identity applies to every table, including an empty truncation.
Powers and sums are normalized, so adding their halves returns the original code. -/

set_option autoImplicit false
set_option maxHeartbeats 990000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients CoordinateCoefficients
open LeanProofs.IPRA.Algebra.FiniteAlgebra (one_vec)
open LeanProofs.IPRA.Foundations.SequenceComposition (sequence_congr_bounded)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic (halfUnit subst_halfUnit)

variable [Coefficients] [CoordinateCoefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem jet_add_halves (q F N A : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (odd : Γ ⊢[PRAAx] rem q two ≐ one) :
    let H := jetScale q F N (halfUnit q) A
    Γ ⊢[PRAAx] jetAdd q F N H H ≐ jetAdd q F N (jetZero q F N) A := by
  intro H
  apply sequence_congr_bounded jetAddBody jetAddBody
  ipra_enter [hi] with [hq,odd] using [H,subst_jetAddData,subst_jetScale,subst_halfUnit,subst_jetZero]
  ipra_scope i sh Δ shifting [q,F,N,A]
  have scale := jet_scale_at q' F' N' (halfUnit q') A' i hi
  refine (jet_add_body _ _ _ _ _).eqTrans (Prf.eqTrans ?_ (jet_add_body _ _ _ _ _).eqSymm)
  refine (sum_congr _ _ scale scale).eqTrans ((add_halves _ _ _ hq odd).eqTrans ?_)
  refine Prf.eqTrans ?_ (sum_congr _ _ (jet_zero_at _ _ _ _ hi).eqSymm (.eqRefl _))
  simp only [coordinate_scale,coordinate_add,coordinate_zero]
  exact one_vec _ _ _

/-- The unit law reduces even the zeroth power, so every power is recovered exactly. -/
theorem jet_add_halves_power (q F R S N A i : PTm n) (hq : Γ ⊢[PRAAx] le two q)
    (odd : Γ ⊢[PRAAx] rem q two ≐ one) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    let Y := jetPower q F R S N A i
    let H := jetScale q F N (halfUnit q) Y
    Γ ⊢[PRAAx] jetAdd q F N H H ≐ Y := by
  have pos := le_trans Common.one_le_two hq
  have e := jet_power_unit q F R S N A i hq hF hR
  exact (jet_add_halves _ _ _ _ pos odd).eqTrans
    ((jet_add_congr _ _ _ (.eqRefl _) e.eqSymm).eqTrans ((jet_zero_add_mul _ _ _ _ _ _ _ pos).eqTrans e))

theorem jet_add_halves_sum (f : PTm 2) (q F N t x : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (odd : Γ ⊢[PRAAx] rem q two ≐ one) :
    let Y := jetSum f q F N t x
    let H := jetScale q F N (halfUnit q) Y
    Γ ⊢[PRAAx] jetAdd q F N H H ≐ Y :=
  (jet_add_halves _ _ _ _ hq odd).eqTrans
    ((jet_add_comm _ _ _ _ _).eqTrans (jet_add_zero_sum _ _ _ _ _ _ hq))

theorem half_double (q F N E : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (odd : Γ ⊢[PRAAx] rem q two ≐ one)
    (norm : Γ ⊢[PRAAx] jetAdd q F N (jetZero q F N) E ≐ E) :
    Γ ⊢[PRAAx] jetScale q F N (halfUnit q) (jetAdd q F N E E) ≐ E :=
  (jet_scale_add_series _ _ _ _ _ _ hq).eqTrans ((jet_add_halves q F N E hq odd).eqTrans norm)

#print axioms jet_add_halves
#print axioms jet_add_halves_power
#print axioms jet_add_halves_sum
#print axioms half_double

end LeanProofs.IPRA.Algebra.FiniteSeries
