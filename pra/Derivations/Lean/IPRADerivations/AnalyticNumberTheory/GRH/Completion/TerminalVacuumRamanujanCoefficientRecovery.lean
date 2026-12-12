import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumRamanujanCramer
import IPRADerivations.Analysis.RationalArithmetic.Representations.GaussianRationalValueEquality

/-! The rational coefficient of the monic remainder is exactly the
original coefficient multiplied by the conductor. The observation
precision is computed from the actual code of its fixed difference. -/

set_option autoImplicit false
set_option maxHeartbeats 300000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumRamanujanCoefficientRecovery

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open CyclotomicExactDegree (cyclotomic_degree_phi)
open CyclotomicProgramTable (cyclotomicDegree)
open GaussianBalancedRadiusSyntax (coefficient)
open GaussianCoefficientL1 (sub_lookup)
open GaussianRationalCoefficientScaling (scaled_lookup scaled_entry_canonical)
open GaussianRationalHorner (canonical canonical_congr qzero qmul)
open GaussianRationalL1 (rawGaussian rawDen raw_den_positive raw_represents)
open GaussianRationalMetric (qsub_canonical bounded_zero_norm)
open GaussianRationalMonicReduction (remainder_length remainder_canonical)
open GaussianRationalNaturalScale (naturalPoint)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalSlackRemoval (precision slack_removal_at)
open GaussianRationalSyntheticDivision (canonical_coefficient_at qmul_congr)
open GaussianRationalValueEquality (equal_values_of_difference_zero recode_equal_of_equal_values)
open GaussianTranslatedNonconstant (recode_eq)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length entry_congr)
open TerminalVacuumCyclotomicPrimitiveCramer (coefficientCap)
open TerminalVacuumRamanujanMonic (difference remainder cost)
open TerminalVacuumRamanujanPolynomial (polynomial polynomial_length coefficient_at)
open TerminalVacuumRamanujanPolynomialEvaluation (scaledPolynomial)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The stored coefficient difference vanishes at a single computed
slack-removal precision, independent of any externally supplied rate. -/
theorem difference_zero (f : PTm 2) (k N x i : PTm n)
    (hP : Γ ⊢[PRAAx] le two (succ k))
    (width : Γ ⊢[PRAAx] succ N ≐ cyclotomicDegree (succ k))
    (hi : Γ ⊢[PRAAx] lt i (phi (succ k))) :
    Γ ⊢[PRAAx] coefficient (difference f k N x) (pred (phi (succ k))) i ≐ qzero := by
  let P := succ k
  let m := phi P
  let D := difference f k N x
  let j := monus (pred m) i
  let c := coefficient D (pred m) i
  let B := coefficientCap P (cost f k N x)
  let t := precision c zero one B
  have h1 : Γ ⊢[PRAAx] le one P := Common.one_le_succ k
  have mpos := AnalyticNumberTheory.Order.phi_pos (Common.pos_of_one_le h1)
  have degree := cyclotomic_degree_phi P h1
  have addr : Γ ⊢[PRAAx] lt j (cyclotomicDegree P) :=
    lt_congr (.eqRefl _) (degree.eqTrans mpos).eqSymm (Order.lt_succ_of_le (Common.monus_le_self (pred m) i))
  have canonical : Γ ⊢[PRAAx] canonical c :=
    canonical_congr (sub_lookup (remainder f k N x) (scaledPolynomial f P N x) (cyclotomicDegree P) j addr)
      (qsub_canonical _ _)
  have close := TerminalVacuumRamanujanCramer.coefficient_bound f k N x i t hP width hi
  have zeroBound := slack_removal_at c zero one B (le_refl _)
    (bound_congr (.eqRefl _) (by ipra_ring) (one_mul (pw two t)).eqSymm close)
  exact GaussianRationalFiniteRoots.canonical_zero_of_norm_zero c canonical
    (bounded_zero_norm c (rawGaussian c) (rawDen c) one (raw_den_positive c) (le_refl _) (raw_represents c) zeroBound)

/-- The exact native monic remainder recovers the scaled coefficient
at its original exponent. -/
theorem coefficient_identity (f : PTm 2) (k N x i : PTm n)
    (hP : Γ ⊢[PRAAx] le two (succ k))
    (width : Γ ⊢[PRAAx] succ N ≐ cyclotomicDegree (succ k))
    (hi : Γ ⊢[PRAAx] lt i (succ N)) :
    Γ ⊢[PRAAx] coefficient (remainder f k N x) N i ≐ qmul (naturalPoint (succ k)) (inst2 f i x) := by
  let P := succ k
  let m := cyclotomicDegree P
  let C := polynomial f N x
  let R := remainder f k N x
  let S := scaledPolynomial f P N x
  let D := difference f k N x
  let j := monus N i
  have h1 : Γ ⊢[PRAAx] le one P := Common.one_le_succ k
  have lengthPhi := width.eqTrans (cyclotomic_degree_phi P h1)
  have sameN : Γ ⊢[PRAAx] N ≐ pred (phi P) := (pred_succ N).eqSymm.eqTrans (congrPred lengthPhi)
  have hiPhi := lt_congr (.eqRefl _) lengthPhi hi
  have hj := Order.lt_succ_of_le (Γ := Γ) (Common.monus_le_self N i)
  have addr := lt_congr (.eqRefl j) width hj
  have slot : Γ ⊢[PRAAx] entry D j ≐ qzero :=
    (entry_congr (.eqRefl D) (congrMonus sameN (.eqRefl i))).eqTrans (difference_zero f k N x i hP width hiPhi)
  have zeroEq := (sub_lookup R S m j addr).eqSymm.eqTrans slot
  have canR : Γ ⊢[PRAAx] canonical (entry R j) :=
    canonical_coefficient_at R j (remainder_canonical _ _ _ _) (lt_congr (.eqRefl _) (remainder_length _ _ _ _).eqSymm addr)
  have inside := lt_congr (.eqRefl j) (polynomial_length f N x).eqSymm hj
  have canS : Γ ⊢[PRAAx] canonical (entry S j) := scaled_entry_canonical C (naturalPoint P) j inside
  have recoded := recode_equal_of_equal_values _ _ (equal_values_of_difference_zero _ _ zeroEq)
  have eq := (recode_eq _ canR).eqSymm.eqTrans (recoded.eqTrans (recode_eq _ canS))
  exact eq.eqTrans ((scaled_lookup C (naturalPoint P) j inside).eqTrans
    (qmul_congr (.eqRefl _) (coefficient_at f N x i hi)))

#print axioms difference_zero
#print axioms coefficient_identity

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumRamanujanCoefficientRecovery
