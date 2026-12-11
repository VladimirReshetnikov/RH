import IPRADerivations.AnalyticNumberTheory.GRH.Completion.FarRightPrincipalColumn

/-! Use the prescribed column at the actual report length. The fixed
observation floor grows linearly in the requested precision and does
not depend on the denominator of the query. -/

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourPrincipalStage

open_ipra
open LeanProofs.IPRA.Analysis
open CountedDiskPrincipalSplitChart (reportSplitStage source_value)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianDyadicRowTail (cutoff)
open GaussianExponentialReference (unit_monotone)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_symmetric
  distance_triangle_same)
open GaussianRationalHorner (evaluate qmul)
open GaussianRationalMetric (bounded distanceBounded qsub)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalSyntheticDivision (qmul_congr qsub_congr)
open GaussianRationalTranslation (evaluate_congr)
open GaussianRootSchedule (binaryLength binary_length_correct)
open PrimeRemainderChartCenter (pole_point_eq_vertex)
open PrimeWindowTowerPrincipalValue (corrected_against_raw_product_at tailCost)
open PrincipalPrescribedCofinalComparison (against_prescribed cost length phaseFloor weightFloor)
open PrincipalTaylorCommonRowError (rawHead)
open PrincipalTaylorPrescribedBudget (prescribedStage)
open PrincipalTaylorSplit (source)
open QuadraticRightBoxGrid (centeredVertex)
open RawCharacterDyadicRate (gap)
open RetainedLocalEvaluatorAgreement (centeredQuery)
open RetainedWideVertexAgreement (query_eq_vertex)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def stage (q J s : PTm n) : PTm n := s+binaryLength (cost q J)

theorem value (s q J L steps K p b a j t C : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hb : Γ ⊢[PRAAx] le one b) (ha : Γ ⊢[PRAAx] le b a)
    (h4 : Γ ⊢[PRAAx] le a (num 4*b)) (hj : Γ ⊢[PRAAx] le j (two*(b*one)))
    (hP : Γ ⊢[PRAAx] le (num 7) p) (hg : Γ ⊢[PRAAx] gap one a b)
    (hC : Γ ⊢[PRAAx] bounded
      (qsub (centeredVertex J b one a j) (centeredVertex J one zero one zero)) C one)
    (hL : Γ ⊢[PRAAx] le (num 8) L)
    (hk : Γ ⊢[PRAAx] le (stage q J s) (succ (reportSplitStage q J L)))
    (hshell : Γ ⊢[PRAAx] le (tailCost C one*unit s) (unit t))
    (hN : Γ ⊢[PRAAx] le (cutoff one t) (length q J L steps))
    (hp : Γ ⊢[PRAAx] le (phaseFloor q J L steps a b j (b*one) b) p)
    (hK : Γ ⊢[PRAAx] le (weightFloor q J L p b) K) :
    let z := centeredVertex J b one a j
    Γ ⊢[PRAAx] distanceBounded (evaluate (source q J (succ (reportSplitStage q J L))) z)
      (qmul (qsub z (centeredVertex J one zero one zero))
        (rawHead (cutoff one t) q K p a b j (b*one) b)) (num 4) (unit s) := by
  intro z
  let x := centeredQuery J a b j (b*one) b
  let k := prescribedStage q J L
  have hu := unit_positive (Γ := Γ) s
  have hk' : Γ ⊢[PRAAx] le one k := le_trans Common.one_le_two (le_add_right two _)
  have paid : Γ ⊢[PRAAx] le (cost q J*unit s) (unit k) :=
    le_trans (le_congr (mul_comm _ _) (pw_add two s (binaryLength (cost q J))).eqSymm
      (mul_le_mul_left (unit s) (binary_length_correct (cost q J)).andE₁))
      (unit_monotone (le_congr (.eqRefl _) (Common.pos_of_one_le hk').eqSymm hk))
  ipra_rcases FarRightPrincipalValue.guards J b one a j hb ha h4 hj (by ipra_le!) as
    ⟨phase,coord,box⟩
  have sample := against_prescribed q J L steps K p a b j (b*one) b hq hL hb hb ha
    phase coord box hp hK
  have eq := query_eq_vertex J b one a j hb
  have read := (source_value (Γ := Γ) q J L x).eqSymm.eqTrans (evaluate_congr (.eqRefl _) eq)
  have shift := qsub_congr eq (pole_point_eq_vertex J)
  have raw := corrected_against_raw_product_at q J K p b one a j one _ t C hq hb hP (le_refl _)
    hg hN (bound_congr shift.eqSymm (.eqRefl _) (.eqRefl _) hC)
  exact distance_congr read (qmul_congr shift (.eqRefl _)) (by ipra_ring) (.eqRefl _)
    (distance_triangle_same _ _ _ _ _ _ hu
      (distance_symmetric _ _ _ _ hu (distance_radius_mono _ _ (cost q J) (unit k) two (unit s)
        (unit_positive k) hu (by ipra_le! with [paid]) sample))
      (distance_radius_mono _ _ (tailCost C one) (unit t) two (unit s) (unit_positive t) hu
        (by ipra_le! with [hshell]) raw))

#print axioms value

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourPrincipalStage
