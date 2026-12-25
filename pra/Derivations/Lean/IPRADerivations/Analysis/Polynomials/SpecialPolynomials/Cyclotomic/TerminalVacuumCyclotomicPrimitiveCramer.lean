import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.TerminalVacuumCyclotomicPrimitiveNodes
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.TerminalVacuumCyclotomicVandermondeEval

/-! The primitive phase Vandermonde estimate has a coefficient bound
whose numerator is independent of the observation precision. -/

set_option autoImplicit false
set_option maxHeartbeats 240000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumCyclotomicPrimitiveCramer

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianBalancedRadiusSyntax (coefficient)
open GaussianCharacteristicFactorBounds (entryBounds rowBounds)
open GaussianCoefficientNameBounds (bounded_radius_mono_one)
open GaussianRationalFiberVandermonde (W W_upper subst_W)
open GaussianRationalMetric (bounded)
open GaussianRationalPowerDifference (bounded_power_integer)
open GaussianRationalReciprocal (bound_congr)
open TerminalVacuumCyclotomicPairSeparation (clock denominator denominator_positive)
open TerminalVacuumCyclotomicPowers (cap)
open TerminalVacuumCyclotomicPrimitiveNodes (nodes nodes_length subst_nodes node_bound separation_at)
open TerminalVacuumCyclotomicVandermondeEval (valuesBounded coefficient_estimate)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def matrixCap (P E : PTm n) := pw cap (phi P)+E

def inverseCap (P : PTm n) := pw (pw (denominator P) (phi P)) (phi P)

def coefficientCap (P E : PTm n) := GaussianScalarCramerBound.cost (phi P) (matrixCap P E) E (inverseCap P)

ipra_subst matrixCap [phi,pw,subst_ap2,cap,PTm.subst_num]

theorem matrix_bound (p P E : PTm n) (hP : Γ ⊢[PRAAx] le one P) :
    Γ ⊢[PRAAx] entryBounds (W (nodes p P) (phi P)) (phi P) (matrixCap P E) := by
  unfold entryBounds rowBounds
  ipra_enter [inside,mode] with [hP] using [subst_matrixCap,subst_nodes,subst_W,phi,subst_ap2]
  ipra_scope [i,j] sh Δ shifting [p,P,E]
  let m := phi P'
  let L := nodes p' P'
  have live := lt_congr (.eqRefl _) (nodes_length p' P').eqSymm inside
  have stored := W_upper L m i j inside live mode
  have powerBound := bounded_power_integer (entry L i) cap j (node_bound p' P' i hP inside)
  have base : Δ ⊢[PRAAx] le one (cap : PTm (n+2)) := pw_one_le (Common.one_le_succ two) (num 8)
  have paid := le_trans (pw_le_pw_exp base (le_of_lt mode)) (le_add_right (pw cap m) E')
  exact bound_congr stored.eqSymm (.eqRefl _) (.eqRefl _) (bounded_radius_mono_one paid powerBound)

/-- At one actual phase table, a uniform bound on its polynomial
observations bounds the original coefficient at a static cost. -/
theorem coefficient_bound (C p P E D i : PTm n) (hP : Γ ⊢[PRAAx] le one P)
    (hp : Γ ⊢[PRAAx] le (clock P) p) (hC : Γ ⊢[PRAAx] length C ≐ phi P)
    (hi : Γ ⊢[PRAAx] lt i (phi P)) (hD : Γ ⊢[PRAAx] le one D)
    (values : Γ ⊢[PRAAx] valuesBounded C (nodes p P) (phi P) E D) :
    Γ ⊢[PRAAx] bounded (coefficient C (pred (phi P)) i) (coefficientCap P E) D := by
  let L := nodes p P
  let m := phi P
  let B := matrixCap P E
  have positive := Common.one_le_of_pos (AnalyticNumberTheory.Order.phi_pos (Common.pos_of_one_le hP))
  have pay : Γ ⊢[PRAAx] le E (B*D) :=
    le_trans (le_add_left E (pw cap m)) (le_congr (Common.mul_one_right B) (.eqRefl _) (mul_le_mul_left B hD))
  have inverse := GaussianVandermondeSeparationReciprocal.reciprocal_of_separated_roots L m (denominator P)
    (nodes_length p P) (denominator_positive P hP) (separation_at p P hP hp)
  exact coefficient_estimate C L m B E D (inverseCap P) i positive hC (nodes_length p P) hi hD pay
    (matrix_bound p P E hP) inverse values

#print axioms matrix_bound
#print axioms coefficient_bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumCyclotomicPrimitiveCramer
