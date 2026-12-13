import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiChartOrigin

/-! Removing the constant damping gives an origin-normalized
holomorphic Jacobi value in the original arithmetic name framework. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiChartNormalization

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianEuclideanDistanceName (pointCN)
open GaussianNameArithmetic (multiplyF multiplyData multiply_fast multiply_equivalent)
open GaussianNameEquivalence (crossEquivalent cross_to_diagonal cross_refl cross_symm cross_trans)
open GaussianNameReciprocal (product_one_left name_fast)
open GaussianNameRingLaws (oneF one_at one_fast multiply_one equivalent_of_envelope)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalPowerDifference (distance_refl_zero)
open GaussianRationalReciprocal (qone)
open GaussianValueNormalizerExtensionality (rawDiagonal)
open TerminalVacuumJacobiChartOverlap (tF cF gF jF tData cData gData jData)
open TerminalVacuumJacobiChartTransitionInverse (inverseF inverseData height transition_apart)
open TerminalVacuumJacobiChartOrigin (gauge_origin)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "o" => ZT.ofNat zero

private theorem original_origin (d x : PTm n) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    Γ ⊢[PRAAx] crossEquivalent jF oneF (jData one d o o) x := by
  refine equivalent_of_envelope _ _ _ _ zero
    (TerminalVacuumJacobiPointName.point_name one d o o (le_refl one) hd) (one_fast x) ?_
  unfold rawDiagonal
  ipra_enter with [hd] using [jData,ZT.subst_ofNat,one]
  ipra_scope j sh Δ
  exact distance_congr (TerminalVacuumJacobiPointName.name_at_origin j (sh d) hd).eqSymm
    (one_at j (sh x)).eqSymm (.eqRefl _) (.eqRefl _) (distance_refl_zero qone (unit j) (unit_positive j))

/-- At zero the native chart reads exactly the fixed damping of
its band. The native original theta value at zero reads one. -/
theorem chart_origin (d H : PTm n) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    Γ ⊢[PRAAx] crossEquivalent cF tF (cData one d H o o) (tData one d zero H) := by
  let G := gData one d H o o
  let T := tData one d zero H
  let J := jData one d o o
  let C := cData one d H o o
  have hG := TerminalVacuumJacobiGaugeName.point_name one d H o o (le_refl one) hd
  have hT := TerminalVacuumJacobiTransitionName.point_name one d zero H (le_refl one) hd
  have hJ := TerminalVacuumJacobiPointName.point_name one d o o (le_refl one) hd
  have read : Γ ⊢[PRAAx] crossEquivalent (multiplyF gF jF) cF (multiplyData gF jF G J) C :=
    TerminalVacuumJacobiGaugeIdentification.named_equivalence one d H o o (le_refl one) hd
  have step := multiply_equivalent gF tF jF oneF G T J T hG hT hJ (one_fast T)
    (cross_to_diagonal _ _ _ _ (gauge_origin one d H (le_refl one) hd))
    (cross_to_diagonal _ _ _ _ (original_origin d T hd))
  exact cross_trans _ _ _ _ _ _ (cross_symm _ _ _ _ read)
    (cross_trans _ _ _ _ _ _ step (multiply_one tF T hT))

def nameF : PR 2 := multiplyF inverseF cF
def data (N d H : PTm n) (a b : ZT n) :=
  multiplyData inverseF cF (inverseData N d zero H) (cData N d H a b)

theorem point_name (N d H : PTm n) (a b : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    Γ ⊢[PRAAx] pointCN nameF (data N d H a b) :=
  multiply_fast _ _ _ _ (name_fast tF _ _ (TerminalVacuumJacobiTransitionName.point_name N d zero H hN hd)
    (transition_apart N d zero H hN hd)) (TerminalVacuumJacobiGaugeValueName.point_name N d H a b hN hd)

/-- Cancelling the fixed damping gives one at the origin of the
holomorphic chart, with independent native observation clocks. -/
theorem normalized_origin (d H : PTm n) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    Γ ⊢[PRAAx] crossEquivalent nameF oneF (data one d H o o) (tData one d zero H) := by
  let T := tData one d zero H
  let I := inverseData one d zero H
  let C := cData one d H o o
  have hT := TerminalVacuumJacobiTransitionName.point_name one d zero H (le_refl one) hd
  have nonzero := transition_apart one d zero H (le_refl one) hd
  have hI := name_fast tF (height d zero H) T hT nonzero
  have hC := TerminalVacuumJacobiGaugeValueName.point_name one d H o o (le_refl one) hd
  have head := multiply_equivalent inverseF inverseF cF tF I I C T hI hI hC hT
    (cross_to_diagonal _ _ _ _ (cross_refl _ _ hI))
    (cross_to_diagonal _ _ _ _ (chart_origin d H hd))
  exact cross_trans _ _ _ _ _ _ head (product_one_left tF _ T hT nonzero)

#print axioms chart_origin
#print axioms normalized_origin

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiChartNormalization
