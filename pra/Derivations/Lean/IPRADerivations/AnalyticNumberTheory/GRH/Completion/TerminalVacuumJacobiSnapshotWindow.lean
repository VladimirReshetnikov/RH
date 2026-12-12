import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiScaleComparison
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiWaveRange
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiWindow
import IPRADerivations.Core.LogicTactics

/-! Cofinal Gaussian coefficient observations in a fixed Jacobi prefix.
Centering makes one coefficient clock work on both signed halves of every
row, for arbitrary signed torsion numerators. -/

set_option autoImplicit false
set_option maxHeartbeats 270000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSnapshotWindow

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open LeanProofs.IPRA.Foundations.SquareRootRelationalCandidates (subst_candidate)
open GaussianCoefficientNameBounds (unit unit_positive subst_unit)
open GaussianExponentialReference (unit_monotone)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono)
open GaussianRationalMetric (distanceBounded)
open QSumTactics (qsum_distance_add_same)
open TerminalVacuumJacobiCoefficient (numerator denominator root)
open TerminalVacuumJacobiIndex (mode)
open TerminalVacuumJacobiScaleComparison (rate sample_at_snapshots)
open TerminalVacuumJacobiSummand (sample wave)
open TerminalVacuumJacobiWaveRange (upper_argument)
open TerminalVacuumJacobiWindow (window body_at subst_data)
open TwistThetaGaussianSchedule (piNumerator piDenominator)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (Q.mk Γ t)
local notation "C" => pw (num 3) (num 8)

def limit (N K : PTm n) := two*N*(K+num 3)
def rowBudget (N K d : PTm n) := two*(C*(num 16*(d+num 4)*(limit N K*limit N K)+num 14))

ipra_subst limit
ipra_subst rowBudget [pw]
ipra_subst piNumerator [BaselQuadrature.Q, GaussianGammaHalfPiName.meshAt, GaussianGammaHalfPiName.meshIndex,
  GaussianGammaHalfPiName.clearing, GaussianGammaHalfPiName.orderAt, GaussianGammaHalfPiName.orderIndex, WallisFinite.Dm]
ipra_subst piDenominator [GaussianArctangentDivisionAngles.quarterDenominator, GaussianGammaHalfPiName.meshAt,
  GaussianGammaHalfPiName.meshIndex, GaussianGammaHalfPiName.clearing, GaussianGammaHalfPiName.orderAt,
  GaussianGammaHalfPiName.orderIndex, WallisFinite.Dm]
ipra_subst root [subst_candidate]
ipra_subst numerator
ipra_subst denominator [subst_unit]

private theorem paid_row (back : Bool) (p q N d r s x K j t : PTm n) (a b : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (hj : Γ ⊢[PRAAx] lt j K)
    (hr : Γ ⊢[PRAAx] le t r) (hs : Γ ⊢[PRAAx] le t s) (hq : Γ ⊢[PRAAx] le t q) :
    let i := mode back N b j
    Γ ⊢[PRAAx] distanceBounded
      (sample p q N (numerator d r) (denominator r) a b i)
      (sample p q N (numerator d s) (denominator s) a b i)
      (C*(num 16*(d+num 4)*(limit N K*limit N K)+num 14)) (unit t) := by
  intro i
  let A := zabs (wave N b i)
  let B := limit N K
  let U := unit r
  let V := unit s
  let W := unit q
  let H := unit t
  have cap : Γ ⊢[PRAAx] le A B :=
    le_trans (upper_argument back N j b hN) (mul_le_mul_left _ (add_le_add_right _ (le_of_lt hj)))
  have capSq := Common.mul_le_mul cap cap
  have hU : Γ ⊢[PRAAx] le H U := unit_monotone hr
  have hV : Γ ⊢[PRAAx] le H V := unit_monotone hs
  have hW : Γ ⊢[PRAAx] le H W := unit_monotone hq
  have left : Γ ⊢[PRAAx] le (H*V) (U*V) := mul_le_mul_right _ hU
  have right : Γ ⊢[PRAAx] le (H*U) (U*V) := le_congr (mul_comm U H) (.eqRefl _) (mul_le_mul_left U hV)
  have paid : Γ ⊢[PRAAx] le
      ((C*(num 8*(rate d r s*(A*A))*W+num 14*(U*V)))*H)
      ((C*(num 16*(d+num 4)*(B*B)+num 14))*((U*V)*W)) := by
    change Γ ⊢[PRAAx] le ((C*(num 8*((((U+V)*d+num 4*(U+V))*(A*A)))*W+num 14*(U*V)))*H)
      ((C*(num 16*(d+num 4)*(B*B)+num 14))*((U*V)*W))
    ipra_le 8*𝔞(C)*(𝔞 d+4)*(𝔞 A)^2*𝔞 W*(sl left+sl right)+
      16*𝔞(C)*(𝔞 d+4)*𝔞 U*𝔞 V*𝔞 W*sl capSq+14*𝔞(C)*𝔞 U*𝔞 V*sl hW
  have hD := Common.one_le_mul _ _ (Common.one_le_mul _ _ (unit_positive (Γ := Γ) r) (unit_positive s))
    (unit_positive q)
  exact distance_radius_mono _ _ _ _ _ _ hD (unit_positive t) paid
    (sample_at_snapshots p q N d r s x a b i hN hd)

/-- Original finite shifted windows with a common cutoff and phase clock
have a dyadic error for two independently clocked CM coefficients. -/
theorem window_at_snapshots (p q N d r s x K t : PTm n) (a b : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (hr : Γ ⊢[PRAAx] le t r) (hs : Γ ⊢[PRAAx] le t s) (hq : Γ ⊢[PRAAx] le t q) :
    Γ ⊢[PRAAx] distanceBounded
      (window p q N (numerator d r) (denominator r) K a b)
      (window p q N (numerator d s) (denominator s) K a b)
      (K*rowBudget N K d) (unit t) := by
  ipra_qsum_dist (rowBudget N K d) (unit t) [hj] with [hN,hd,hr,hs,hq] using
    [window,subst_data,subst_rowBudget,subst_unit,subst_numerator,subst_denominator]
  ipra_scope j sh Δ
  let w := fun (z : ZT n) => z.subst (fun i => var i.succ)
  let c := numerator (sh d) (sh r)
  let e := denominator (sh r)
  let c' := numerator (sh d) (sh s)
  let e' := denominator (sh s)
  have termAt (back : Bool) := paid_row back (sh p) (sh q) (sh N) (sh d) (sh r) (sh s)
    (sh x) (sh K) j (sh t) (w a) (w b) hN hd hj hr hs hq
  have fold := qsum_distance_add_same (unit_positive (sh t)) (termAt false) (termAt true)
  have budget : Δ ⊢[PRAAx]
      C*(num 16*(sh d+num 4)*(limit (sh N) (sh K)*limit (sh N) (sh K))+num 14)+
      C*(num 16*(sh d+num 4)*(limit (sh N) (sh K)*limit (sh N) (sh K))+num 14) ≐
      rowBudget (sh N) (sh K) (sh d) := by
    unfold rowBudget
    ipra_ring
  exact distance_congr (body_at (sh p) (sh q) (sh N) c e j (w a) (w b)).eqSymm
    (body_at (sh p) (sh q) (sh N) c' e' j (w a) (w b)).eqSymm budget (.eqRefl _) fold

#print axioms window_at_snapshots

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSnapshotWindow
