import IPRADerivations.AnalyticNumberTheory.GRH.Completion.CyclotomicTowerConductor
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.CyclotomicTowerCoefficient
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.CyclotomicTowerSubstitutionDifferent
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.CyclotomicTowerSubstitutionPhi
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.CyclotomicTowerNormDifferent

/-! The tower multiplier divides every numerator of the computed different. The quotient and support facts are obtained from exact division and the degree equality. -/

set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CyclotomicTower

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qadd qmul evaluate)
open GaussianRationalSyntheticDivision (qone qmul_congr qadd_congr qsub_congr)
open GaussianRationalMonicReduction (evaluate_congr)
open GaussianRationalReciprocal (power)
open GaussianRationalPowerAlgebra (power_composition)
open CyclotomicFactorPrimeExact (binomial_value)
open CoprimeStagesLists (mul plus nil unit mul_value plus_value nil_value unit_value subst_nil subst_unit)
open CoprimeStagesProducts (phi gauss gauss_zero gauss_skip gauss_take gauss_keep binomial_split)
open CoprimeStagesPairwise (binomial_coprime binomial_congr pairA pairBeta)
open TerminalVacuumCyclotomicExactness (exact_through)

local notation "binomial" => GaussianRationalPowerMinusOne.polynomial
open CyclotomicTowerSubstitution (compose compose_value)
open CoprimeStagesLists (bezout_product bezout_cofactor)
open CoprimeStagesLists (value_canonical)
open CoprimeStagesProducts (subst_phi)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open CyclotomicTowerSubstitution (subst_compose)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open GaussianTranslatedNonconstant (recode)
open CyclotomicProgramTable (cyclotomicDegree)
open CyclotomicRowsConstantBridge (monic_list_length monic_list_lead)
open CyclotomicTowerSubstitution (compose_length compose_leading monic_entry)
open CyclotomicExactDegree (cyclotomic_degree_phi)
open CyclotomicExactDegree (cyclotomic_degree_congr)
open FinalLevelPlaceCount (fullCount full_count_eq)
open PrimeRemainderAdmissibleConductor (conductor)
open PrimeRemainderAdmissibleRanks (placePeriod placePeriodExponent fieldExponent)
open CyclotomicProgramTable (cyclotomicRow cyclotomic_row_shape cyclotomic_row_integer
  cyclotomic_row_length subst_cyclotomicDegree subst_cyclotomicRow)
open CyclotomicCompositeValues (phi_degree_positive)
open CyclotomicRowsEulerRows (differentRows subst_differentRows)
open CyclotomicTowerSubstitution (phi_zero different_dvd)
open CyclotomicTowerNormRows (divisible)
open CyclotomicTowerNormDifferent (different_bound)
open FinalLevelDifferentNorm (discriminant)
open FinalLevelTargetPower (levelPower)
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open RationalSupMetric (numeratorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem divides_at (d r i : PTm n) (hd : Γ ⊢[PRAAx] le one d)
    (hr : Γ ⊢[PRAAx] le one r)
    (deg : Γ ⊢[PRAAx] cyclotomicDegree (r*d) ≐ r*cyclotomicDegree d)
    (hi : Γ ⊢[PRAAx] lt i (cyclotomicDegree (r*d))) :
    let F := cyclotomicRow (r*d)
    let f := cyclotomicDegree (r*d)
    Γ ⊢[PRAAx] dvd r (zabs (numeratorOf (entry (entry (differentRows F f) i) zero))) := by
  intro F f
  have shape := cyclotomic_row_shape (Γ := Γ) (r*d)
  have hf := phi_degree_positive (r*d) (Common.one_le_mul _ _ hr hd)
  refine different_dvd F f r _ i shape (cyclotomic_row_integer _) hi hr deg (.impI ?_)
    (CyclotomicTowerReduction.coefficient F f i hf (cyclotomic_row_length _) shape hi)
  exact phi_zero d r _ _ hr.wk deg.wk (quotient_length d r) (factor d r hd.wk hr.wk)
    (succ i) hi.wk Prf.hyp0

theorem divides (d r : PTm n) (hd : Γ ⊢[PRAAx] le one d)
    (hr : Γ ⊢[PRAAx] le one r)
    (deg : Γ ⊢[PRAAx] cyclotomicDegree (r*d) ≐ r*cyclotomicDegree d) :
    let F := cyclotomicRow (r*d)
    let f := cyclotomicDegree (r*d)
    Γ ⊢[PRAAx] divisible (differentRows F f) f r := by
  dsimp only [divisible]
  ipra_enter [hi] with [hd,hr,deg] using [subst_cyclotomicDegree,subst_cyclotomicRow,subst_differentRows]
  exact divides_at _ _ _ hd hr deg hi

#print axioms divides_at
#print axioms divides

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CyclotomicTower
