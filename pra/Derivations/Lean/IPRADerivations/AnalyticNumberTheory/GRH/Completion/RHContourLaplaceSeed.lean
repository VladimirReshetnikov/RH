import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourLaplaceWindow
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourWindowWeight
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourRightPoleGap

/-! Recover the weighted seed from unweighted Laplace sums on the
right disk. Only the bound on the fixed quadratic weight is charged
to the precision of the unweighted comparison. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 2000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourLaplaceSeed

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open ChartDictionaryAffine (centre_cap_at)
open GaussianCoefficientNameBounds (bounded_radius_mono unit unit_positive)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_symmetric)
open GaussianRationalHorner (evaluate qadd qmul)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalReciprocal (reciprocal qone)
open GaussianRationalRoundedPower (distance_mul_left_one)
open ModelGermWeighted (weightedSum)
open RHContourChartPoles (pole)
open RHContourLaplaceWindow (polynomial polynomial_length value evaluation)
open RHContourSeed (seed)
open RHContourShiftedSeed (rightCentre)
open RHContourThreeSides (base)
open RHContourWindowWeight (cost cost_positive right_disk)
open WeightedContourNode (windowTable chartModel chart_weighted_model window_table_evaluation)
open WeightedContourRH (chartOrigin)
open WeightedContourTables (weightTable)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def denominator (J H f p : PTm n) := cost J H f (chartOrigin J)*unit (succ p)

ipra_subst denominator

theorem denominator_positive (J H f p : PTm n) :
    Γ ⊢[PRAAx] le one (denominator J H f p) :=
  Common.one_le_mul _ _ (cost_positive _ _ _ _) (unit_positive _)

theorem at_right (J H S Pw d K C E κ f Ru Rt p v : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hE : Γ ⊢[PRAAx] le one E) (hC : Γ ⊢[PRAAx] le C E)
    (hf : Γ ⊢[PRAAx] qmul f (reciprocal f) ≐ qone)
    (hP : Γ ⊢[PRAAx] length Pw ≐ succ d)
    (hv : Γ ⊢[PRAAx] bounded v one (num 16*S))
    (approx : let z := qadd (rightCentre J S) v
      Γ ⊢[PRAAx] distanceBounded (chartModel K (pole J C E) κ f (chartOrigin J) Ru Rt z)
        (evaluate Pw z) one (denominator J H f p)) :
    let z := qadd (rightCentre J S) v
    Γ ⊢[PRAAx] distanceBounded (evaluate (windowTable Pw d f (chartOrigin J)) z)
      (weightedSum K (pole J C E) κ f (chartOrigin J) Ru Rt z) one (unit (succ p)) := by
  intro z
  let W := weightTable f (chartOrigin J)
  have hD := denominator_positive (Γ := Γ) J H f p
  have h₂ := Common.one_le_mul _ _ Common.one_le_two hS
  have h₁₆ : Γ ⊢[PRAAx] le one (num 16*S) := by ipra_pos with [hS]
  have upper := centre_cap_at _ _ _ _ _ _ _ (right_disk J H S W hS)
    (bounded_radius_mono _ _ _ _ _ h₁₆ h₂ (by ipra_le!) hv)
  have hW : Γ ⊢[PRAAx] bounded (evaluate W z) (cost J H f (chartOrigin J)) one :=
    bounded_radius_mono _ _ _ _ _ (le_refl _) (le_refl _) (by ipra_le! using [cost,W]) upper
  have model := chart_weighted_model K (pole J C E) κ f (chartOrigin J) Ru Rt z hf
    (RHContourRightPoleGap.clear J S zero one v hS (le_refl _) (zero_le _) hv)
    (RHContourRightPoleGap.clear_one J S v hS hv)
    (RHContourRightPoleGap.clear J S C E v hS hE hC hv)
  have read := (window_table_evaluation Pw d f (chartOrigin J) z hP).eqTrans (qmul_commutative _ _)
  exact distance_radius_mono _ _ _ _ _ _ hD (unit_positive _) (by ipra_le! using [denominator])
    (distance_congr read.eqSymm model (.eqRefl _) (.eqRefl _)
      (distance_mul_left_one hD hW (distance_symmetric _ _ _ _ hD approx)))

variable (weight argument : PTm 2)

/-- The unweighted statement on the shifted physical disk. -/
def samples (J H S N d x r K C E κ f Ru Rt p : PTm n) : Fm PTm n :=
  .all (bounded (var 0) one (num 16*Syn.shift S) ⟶
    let z := qadd (rightCentre (Syn.shift J) (Syn.shift S)) (var 0)
    distanceBounded (chartModel (Syn.shift K) (pole (Syn.shift J) (Syn.shift C) (Syn.shift E))
      (Syn.shift κ) (Syn.shift f) (chartOrigin (Syn.shift J)) (Syn.shift Ru) (Syn.shift Rt) z)
      (value weight argument (Syn.shift N) (Syn.shift d) (Syn.shift x) (Syn.shift r) z)
      one (denominator (Syn.shift J) (Syn.shift H) (Syn.shift f) (Syn.shift p)))

ipra_subst samples [Syn.shift_subst,Syn.subst_shift,rightCentre,base,pole]

theorem seed_of_samples (J H S N d x r K C E κ f Ru Rt p : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hE : Γ ⊢[PRAAx] le one E) (hC : Γ ⊢[PRAAx] le C E)
    (hf : Γ ⊢[PRAAx] qmul f (reciprocal f) ≐ qone)
    (h : Γ ⊢[PRAAx] samples weight argument J H S N d x r K C E κ f Ru Rt p) :
    let Pw := polynomial weight argument d N x r
    Γ ⊢[PRAAx] seed (windowTable Pw d f (chartOrigin J)) K (pole J C E) κ f
      (chartOrigin J) Ru Rt (rightCentre J S) S p := by
  dsimp only
  unfold seed
  ipra_enter [hv] with [hS,hE,hC,hf,h] using [rightCentre,base,pole]
  ipra_scope v sh Δ shifting [J,H,S,N,d,x,r,K,C,E,κ,f,Ru,Rt,p]
  ipra_specialize h at v as point with [hv] using [samples,rightCentre,base,pole]

  let z := qadd (rightCentre J' S') v
  have len := polynomial_length (Γ := Δ) weight argument d' N' x' r'
  have val := evaluation (Γ := Δ) weight argument d' N' x' r' z
  exact at_right J' H' S' _ d' K' C' E' κ' f' Ru' Rt' p' v hS hE hC hf len hv
    (distance_congr (.eqRefl _) val.eqSymm (.eqRefl _) (.eqRefl _) point)

#print axioms at_right
#print axioms seed_of_samples

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourLaplaceSeed
