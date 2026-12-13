import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassReduction

/-! The initial cyclic vector is the constant one polynomial in descending order.
Its value is one at every Gaussian input, including all primitive sampling nodes. -/

set_option autoImplicit false
set_option maxHeartbeats 180000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborTraceReduction

open_ipra
open LeanProofs.IPRA.Analysis

open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length entry_congr)
open GaussianRationalHorner (qadd qmul qzero canonical evaluate)
open GaussianPolynomialMonicCompanion (rowShape values values_length monicValues)
open GaussianMonicCyclicBasis (orbit subst_orbit orbit_basis orbit_zero orbit_succ basis)
open GaussianPolynomialMultiplicationMatrix (slot slot_range slot_pred)
open GaussianRationalFiberVandermonde (table subst_table table_lookup delta)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianBalancedRadiusSyntax (coefficient)
open RationalMonicVandermondeResidual (coefficientRows subst_coefficientRows)
open RationalGaussianEmbedding (embed scalarZero subst_embed subst_scalarZero)
open CyclotomicProgramTable (cyclotomicRow cyclotomicDegree subst_cyclotomicRow)
open CenteredGeometricPrimeModelGuard (totient_positive)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q i j k r : PTm n}

open GaussianMonicCyclicBasis (unitRows unit_shape subst_unitRows)
open GaussianRationalSyntheticDivision (qone qone_canonical qmul_congr)
open GaussianRationalMonicReduction (constant constant_length constant_evaluation subst_constant
  singleton_lookup singleton_length)
open GaussianTranslatedNonconstant (recode_eq)
open GaussianRationalLagrangeCardinals (delta_equal delta_unequal)
open GaussianRationalPolynomialBuffers (pad_leading pad_tail)
open GaussianPolynomialMonicCompanion (subst_values)
open GaussianRationalHorner (hornerF subst_evaluate)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_triangle_same
  distance_symmetric)
open GaussianRationalMetric (distanceBounded bounded)
open GaussianRationalReciprocal (power bound_congr)
open GaussianCoefficientNameBounds (unit unit_positive subst_unit)
open GaussianPolynomialMultiplicationResidualBound (leadingRows approximate_stage_evaluation)
open GaussianRationalVariableHornerBudget (denominator denominator_positive)
open TerminalVacuumCyclotomicPowers (generator cap)
open TerminalVacuumCyclotomicResidualClock (clock)

def source (m : PTm n) := values (unitRows m) m (embed scalarZero)
ipra_subst source [subst_values,subst_unitRows,subst_embed,subst_scalarZero]

theorem source_entry (m : PTm n) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] entry (source m) i ≐ delta (succ i) m := by
  have row : Γ ⊢[PRAAx] entry (unitRows m) i ≐ GaussianRationalMonicReduction.singleton (delta (succ i) m) := by
    simpa [unitRows,GaussianMonicCyclicBasis.unitBody,inst2] using
      LeanProofs.IPRA.Foundations.MasterCertificate.sequence_decode
        GaussianMonicCyclicBasis.unitBody (x := m) hi
  exact (GaussianPolynomialMonicCompanion.values_lookup _ _ _ _ hi).eqTrans
    ((GaussianPolynomialMonicCompanion.evaluation_congr row (.eqRefl _)).eqTrans
      ((GaussianRationalMonicReduction.singleton_evaluation _ _).eqTrans
        (recode_eq _ (GaussianRationalFiberVandermonde.delta_canonical _ _))))

theorem source_constant (m : PTm n) (hm : Γ ⊢[PRAAx] le one m) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] entry (source m) i ≐ entry (constant qone m) i := by
  refine (source_entry _ hi).eqTrans ?_
  have e := Common.pos_of_one_le hm
  ipra_rcases lt_or_le i (pred m) as h | h with [hi,e]
  · have ne := GaussianRationalMonicReconstruction.different_of_lt
        (lt_congr (.eqRefl (succ i)) e.eqSymm ((succ_monus_succ _ _).eqTrans h))
    exact (delta_unequal _ _ ne).eqTrans (pad_leading _ _ _ h).eqSymm
  · have pos : le (pred m) i :: Γ ⊢[PRAAx] i ≐ pred m :=
      le_antisymm ((succ_monus_succ _ _).eqSymm.eqTrans (lt_congr (.eqRefl _) e hi)) h
    refine (delta_equal _ _ ((congrSucc pos).eqTrans e.eqSymm)).eqTrans (Prf.eqSymm ?_)
    exact (entry_congr (.eqRefl _) (pos.eqTrans (add_zero _).eqSymm)).eqTrans
      ((pad_tail _ _ _ (lt_congr (.eqRefl zero) (singleton_length _).eqSymm (le_refl one))).eqTrans
        (singleton_lookup _))

theorem source_one (m z : PTm n) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] evaluate (source m) z ≐ qone := by
  refine (congrAp3 hornerF (values_length _ _ _) (.eqRefl _) (.eqRefl _)).eqTrans ?_
  refine (GaussianRationalLinearProduct.horner_ext (source m) (constant qone m) z m m ?_ (le_refl _)).eqTrans ?_
  · ipra_enter [hi] with [hm] using [subst_entry,subst_source,subst_constant,GaussianRationalSyntheticDivision.subst_qone]
    exact source_constant _ hm hi
  · exact (congrAp3 hornerF (constant_length _ _ hm).eqSymm (.eqRefl _) (.eqRefl _)).eqTrans
      ((constant_evaluation _ _ _).eqTrans (recode_eq _ qone_canonical))

#print axioms source_one

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborTraceReduction
