import IPRADerivations.AnalyticNumberTheory.GRH.Completion.CyclotomicTowerEquality
import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Finite.FinalLevelPlaceCount

/-! At the actual moving conductor the multiplier has only the primes 2 and 3. Both already divide the initial modulus, so the full degree identity applies. -/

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

variable {n : ℕ} {Γ : List (Fm PTm n)}

def ratio (x : PTm n) := num 3*placePeriod (fieldExponent x)*pw two (fieldExponent x)

theorem positive (x : PTm n) : Γ ⊢[PRAAx] le one (ratio x) := by
  ipra_pos using [ratio,placePeriod]

theorem read (d x : PTm n) : Γ ⊢[PRAAx] ratio x*d ≐ conductor d x :=
  mul_comm _ _

theorem degree (d x : PTm n) (hd : Γ ⊢[PRAAx] le one d)
    (six : Γ ⊢[PRAAx] dvd (num 6) d) :
    Γ ⊢[PRAAx] cyclotomicDegree (ratio x*d) ≐ ratio x*cyclotomicDegree d := by
  have h := Common.one_le_mul _ _ hd (positive (Γ := Γ) x)
  exact (cyclotomic_degree_congr (read d x)).eqTrans ((cyclotomic_degree_phi _ h).eqTrans
    ((full_count_eq d x hd six).eqTrans (congrMul (.eqRefl _) (cyclotomic_degree_phi d hd).eqSymm)))

theorem row (d x i : PTm n) (hd : Γ ⊢[PRAAx] le one d)
    (six : Γ ⊢[PRAAx] dvd (num 6) d) (hi : Γ ⊢[PRAAx] le i (fullCount d x)) :
    Γ ⊢[PRAAx] recode (entry (phi (conductor d x)) i) ≐
      recode (entry (compose (phi d) (ratio x)) i) := by
  have h := (cyclotomic_degree_congr (read (Γ := Γ) d x)).eqTrans
    (cyclotomic_degree_phi _ (Common.one_le_mul _ _ hd (positive x)))
  have e := equal_degree d (ratio x) i hd (positive x) (degree d x hd six)
    (le_congr (.eqRefl _) h.eqSymm hi)
  ipra_transport e with [read d x]

#print axioms positive
#print axioms read
#print axioms degree
#print axioms row

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CyclotomicTower
