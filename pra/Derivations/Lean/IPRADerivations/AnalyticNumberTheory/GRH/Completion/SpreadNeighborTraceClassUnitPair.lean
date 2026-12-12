import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Phases.CharacterRootUnitReserve
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassUnitTrace

/-! Control one row of the actual primitive embedding Gram matrix.
Use multiplication by the common phase followed by conjugation.
Unit modulus of a sample is only approximate. -/

set_option autoImplicit false
set_option maxHeartbeats 145000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborCyclotomic

open_ipra
open LeanProofs.IPRA.Analysis

open LeanProofs.IPRA.DiophantineNumberTheory.Coprime
open LeanProofs.IPRA.AnalyticNumberTheory.Mobius (muP muN)
open LeanProofs.IPRA.AnalyticNumberTheory.ConvolutionSigned (convolution weight productLaw)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (val isP)
open LeanProofs.IPRA.Signum (sg sg_zero sg_succ)
open TerminalVacuumRamanujanCycle (amount subst_amount)
open SourceCoefficientReductionSignedScalar (signed signed_congr signed_congr_parts signed_mul subst_signed)

variable {n : ℕ} {Γ : List (Fm PTm n)} {a b m p q k y d e : PTm n}

open CharacterRootObservation (rootSample subst_rootSample rootSample_canonical)
open CharacterRootPhaseCutoffs (phasePrecisionFloor productBudget)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric distance_triangle_same)
open GaussianRationalConjugation (point subst_point point_bound)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalHorner (qmul subst_qmul)
open TerminalVacuumCyclotomicCompactTrace (compactTerm compact_at subst_compactTerm powerTrace)
open TerminalVacuumCyclotomicPrimitiveLabels (label)
open CharacterCyclicRootMultiplication (cyclic_root_product cyclicProductBudget)
open GaussianRationalRoundedPower (distance_mul_left_one)
def pairBound : PTm n := pw (num 3) (num 8)
open TerminalVacuumRamanujanSchedule (phase)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)

open LeanProofs.IPRA.DiophantineNumberTheory.ModularCertificate (rem_add_congr)
open GaussianReciprocalHorner (qmul_one_right)
open CharacterRootWrappedProduct (root_sample_bounded)
open GaussianExponentialRealPart (conjugate_product)
open CharacterRootUnitReserve (root_norm_square_distance)

def pairCost : PTm n := pairBound*cyclicProductBudget + pairBound*productBudget

theorem offset_label (i j r : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] rem (rem (offset q i j*r) q+rem (j*r) q) q ≐ rem (i*r) q := by
  have v := Common.pos_of_one_le hq
  refine (rem_add_congr v (Division.rem_idempotent v) (Division.rem_idempotent v)).eqTrans ?_
  refine (congrAp2 remF ?_ (.eqRefl q)).eqTrans (rem_add_mul' (q:=j*r) v)
  unfold offset
  ipra_rw [v,pred_succ]; ipra_ring

theorem sampled_pair (i j r t : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (late : Γ ⊢[PRAAx] le (phasePrecisionFloor t) p) :
    Γ ⊢[PRAAx] distanceBounded
      (qmul (point (compactTerm p q j r)) (compactTerm p q i r))
      (compactTerm p q (offset q i j) r) pairCost (unit t) := by
  let a := label q r
  let X := compactTerm p q (offset q i j) r
  let Y := compactTerm p q j r
  let Z := compactTerm p q i r
  let W := point Y
  have hu := unit_positive (Γ := Γ) t
  have h (l : PTm n) : Γ ⊢[PRAAx] lt (rem (l*a) q) q :=
    (div_mod_at (x := l*a) (Common.pos_of_one_le hq)).andE₂
  have bound (l : PTm n) : Γ ⊢[PRAAx] bounded (compactTerm p q l r) pairBound one :=
    root_sample_bounded p q _ hq (le_of_lt (h l))
  have eq : Γ ⊢[PRAAx] rootSample p q (rem (rem (offset q i j*a) q+rem (j*a) q) q) ≐ rootSample p q (rem (i*a) q) := by
    ipra_congr (rootSample (var 0) (var 1) (var 2) : PTm 3)
      with [.eqRefl p,.eqRefl q,offset_label i j a hq] using [subst_rootSample]
  have mul : Γ ⊢[PRAAx] distanceBounded (qmul X Y) Z cyclicProductBudget (unit t) :=
    distance_congr (.eqRefl _) eq (.eqRefl _) (.eqRefl _)
      (cyclic_root_product p q _ _ t hq (h (offset q i j)) (h j) late)
  have first := distance_mul_left_one hu (point_bound Y pairBound one (le_refl one) (bound j))
    (distance_symmetric _ _ _ _ hu mul)
  have norm := distance_congr (conjugate_product Y).eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _)
    (root_norm_square_distance p q _ t hq (le_of_lt (h j)) late)
  have second := distance_mul_left_one hu (bound (offset q i j)) norm
  have join : Γ ⊢[PRAAx] qmul X (qmul Y W) ≐ qmul W (qmul X Y) := by ipra_gauss_eq
  exact distance_triangle_same _ _ _ _ _ _ hu first
    (distance_congr join (qmul_one_right X (rootSample_canonical _ _ _)) (.eqRefl _) (.eqRefl _) second)

#print axioms sampled_pair

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborCyclotomic
