import IPRADerivations.Analysis.LinearAlgebra.Gram.GaussianGramPilot
import IPRADerivations.Analysis.RationalArithmetic.Scaling.GaussianRationalNaturalPoint
import IPRADerivations.Analysis.RationalArithmetic.Powers.GaussianPowers.GaussianRationalPowerDifference
import IPRADerivations.Analysis.LinearAlgebra.Determinants.SpecialMatrices.GaussianScalarDiagonalDeterminant

/-! Use a one-dimensional diagonal pilot for a known positive scalar.
Its determinant and its sole entry are both exactly that scalar. -/

set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell one_mul_canonical)
open GaussianScalarDiagonalDeterminant (diagonal diagonal_lookup weight_upper one_diagonal_raw)
open GaussianScalarDeterminant (scalarDet subst_scalarDet)
open GaussianRationalNaturalScale (naturalPoint)
open GaussianRationalHorner (qzero ofGaussian_canonical)
open GaussianRationalFiberVandermonde (delta)
open GaussianRationalSyntheticDivision (qone qmul_congr)
open GaussianTranslatedNonconstant (recode_eq)
open GaussianCharacteristicFactorBounds (entryDistances rowDistances)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono)
open GaussianRationalPowerDifference (distance_refl_zero)
open GaussianRationalNaturalScale (natural_point_ne_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def unitPilot (B : PTm n) := diagonal (naturalPoint B) one one

theorem pilot_entry (B : PTm n) :
    Γ ⊢[PRAAx] cell (unitPilot B) zero zero ≐ naturalPoint B := by
  have e : Γ ⊢[PRAAx] delta zero zero ≐ qone :=
    Analysis.RationalArithmetic.select_one _ _ _ (eqb_of_eq (.eqRefl zero))
  have h : Γ ⊢[PRAAx] lt zero one := le_refl one
  exact (diagonal_lookup _ _ _ _ _ h h).eqTrans
    ((qmul_congr e (weight_upper _ _ _ h)).eqTrans (one_mul_canonical _ (ofGaussian_canonical _ _ h)))

theorem pilot_determinant (B m : PTm n) (hm : Γ ⊢[PRAAx] m ≐ one) :
    Γ ⊢[PRAAx] scalarDet (unitPilot B) m ≐ naturalPoint B := by
  ipra_rw [hm] using [subst_scalarDet]
  exact (one_diagonal_raw _).eqTrans (recode_eq _ (ofGaussian_canonical _ _ (le_refl one)))

theorem pilot_regular (B m : PTm n) (hm : Γ ⊢[PRAAx] m ≐ one)
    (pos : Γ ⊢[PRAAx] le one B) :
    Γ ⊢[PRAAx] neg (scalarDet (unitPilot B) m ≐ qzero) :=
  .impI ((natural_point_ne_zero pos).wk.impE ((pilot_determinant B m hm).wk.eqSymm.eqTrans Prf.hyp0))

theorem single_distance (U X m Q : PTm n) (hm : Γ ⊢[PRAAx] m ≐ one)
    (hq : Γ ⊢[PRAAx] le one Q)
    (e : Γ ⊢[PRAAx] cell U zero zero ≐ cell X zero zero) :
    Γ ⊢[PRAAx] entryDistances U X m one Q := by
  unfold entryDistances rowDistances
  ipra_enter [hi,hj] with [hm,hq,e] using [subst_cell]
  ipra_scope [i,j] sh Δ shifting [U,X,m,Q]
  have l := le_antisymm (Order.le_of_lt_succ (lt_congr (.eqRefl _) hm hi)) (zero_le _)
  have r := le_antisymm (Order.le_of_lt_succ (lt_congr (.eqRefl _) hm hj)) (zero_le _)
  ipra_rw [l,r] using [subst_cell]
  exact distance_congr (.eqRefl _) e (.eqRefl _) (.eqRefl _)
    (distance_radius_mono _ _ zero Q' one Q' hq hq
      (le_congr (zero_mul Q').eqSymm (.eqRefl _) (zero_le _)) (distance_refl_zero _ _ hq))

#print axioms pilot_entry
#print axioms pilot_determinant
#print axioms pilot_regular
#print axioms single_distance

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample

namespace LeanProofs.IPRA.Analysis.GaussianGramEstimates

export LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample
  (unitPilot pilot_entry pilot_determinant pilot_regular single_distance)

end LeanProofs.IPRA.Analysis.GaussianGramEstimates
