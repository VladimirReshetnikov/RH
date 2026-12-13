import IPRADerivations.AnalyticNumberTheory.GRH.Completion.CyclotomicTowerDifferent

/-! The actual different has a common divisor as large as the eleventh power of the cutoff. Keep the root discriminant estimate entirely in integer powers. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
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

theorem at_conductor (d x : PTm n) (hd : Γ ⊢[PRAAx] le one d)
    (six : Γ ⊢[PRAAx] dvd (num 6) d) :
    let q := conductor d x
    let f := fullCount d x
    Γ ⊢[PRAAx] divisible (differentRows (cyclotomicRow q) f) f (ratio x) := by
  intro q f
  have u := divides d (ratio x) hd (positive x) (degree d x hd six)
  have eq : Γ ⊢[PRAAx] cyclotomicDegree (ratio x*d) ≐ f :=
    (cyclotomic_degree_congr (read d x)).eqTrans (cyclotomic_degree_phi _ (Common.one_le_mul _ _ hd (positive x)))
  ipra_transport u with [eq,read d x]

theorem ratio_lower (x : PTm n) (hx : Γ ⊢[PRAAx] le one x) :
    Γ ⊢[PRAAx] le (pw x (num 11)) (ratio x) := by
  let m := PrimeRemainderAdmissibleRanks.nearRank x
  have u := PrimeRemainderAdmissibleRanks.admissible_rank_bounds x hx
  have eq : Γ ⊢[PRAAx] pw (m*m) (num 11) ≐ pw two (fieldExponent x) :=
    Prf.eqTrans (by ipra_pow_eq : Γ ⊢[PRAAx] pw (m*m) (num 11) ≐ pw m (num 22))
      u.andE₂.andE₂.andE₂.andE₂.eqSymm
  have hp : Γ ⊢[PRAAx] le one (num 3*placePeriod (fieldExponent x)) := by
    ipra_pos using [placePeriod]
  exact le_trans (le_congr (.eqRefl _) eq (pw_le_pw (num 11) u.andE₁))
    (le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right _ hp))

theorem lower (d t x : PTm n) (hd : Γ ⊢[PRAAx] le one d)
    (six : Γ ⊢[PRAAx] dvd (num 6) d) (hx : Γ ⊢[PRAAx] le one x)
    (pos : let F := cyclotomicRow (conductor d x)
           let f := fullCount d x
           Γ ⊢[PRAAx] le one (discriminant F (differentRows F f) t f)) :
    let F := cyclotomicRow (conductor d x)
    let f := fullCount d x
    Γ ⊢[PRAAx] le (pw (pw x (num 11)) (levelPower f))
      (discriminant F (differentRows F f) t f) := by
  intro F f
  let q := conductor d x
  have hq : Γ ⊢[PRAAx] le one q := Common.one_le_mul _ _ hd (positive x)
  have deg := cyclotomic_degree_phi q hq
  have h := CyclotomicProgramCyclotomicLevel.cyclotomic_rows_at q f deg
  have hf := le_congr (.eqRefl _) deg (phi_degree_positive _ hq)
  exact le_trans (pw_le_pw _ (ratio_lower x hx))
    (different_bound F t f _ hf (positive x) h.andE₁ h.andE₂.andE₁ h.andE₂.andE₂
      (at_conductor d x hd six) pos)

#print axioms at_conductor
#print axioms ratio_lower
#print axioms lower

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CyclotomicTower
