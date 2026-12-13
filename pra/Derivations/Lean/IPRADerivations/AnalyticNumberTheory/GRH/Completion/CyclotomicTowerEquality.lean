import IPRADerivations.AnalyticNumberTheory.GRH.Completion.CyclotomicTowerFactor
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.CyclotomicTowerSubstitutionMonic

/-! At equal degree the monic divisor is the whole substituted polynomial. This compares actual computed coefficients at all addresses, with canonical recoding. -/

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

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem phi_length (d : PTm n) : Γ ⊢[PRAAx] length (phi d) ≐ succ (cyclotomicDegree d) :=
  monic_list_length _ _

theorem phi_lead (d : PTm n) : Γ ⊢[PRAAx] entry (phi d) zero ≐ qone :=
  monic_list_lead _ _

theorem equal_degree (d r i : PTm n) (hd : Γ ⊢[PRAAx] le one d) (hr : Γ ⊢[PRAAx] le one r)
    (deg : Γ ⊢[PRAAx] cyclotomicDegree (r*d) ≐ r*cyclotomicDegree d)
    (hi : Γ ⊢[PRAAx] le i (cyclotomicDegree (r*d))) :
    Γ ⊢[PRAAx] recode (entry (phi (r*d)) i) ≐ recode (entry (compose (phi d) r) i) := by
  have h := compose_length _ r _ (phi_length (Γ := Γ) d)
  have lead := (compose_leading _ _ _ (phi_length d) hr).eqTrans (phi_lead d)
  exact monic_entry _ _ _ _ _ _ (phi_length _) (phi_lead _)
    (h.eqTrans (congrSucc ((mul_comm _ _).eqTrans deg.eqSymm))) lead
    (quotient_length d r) (factor d r hd hr) hi

#print axioms phi_length
#print axioms phi_lead
#print axioms equal_degree

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CyclotomicTower
