import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiGaugeDecay
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiGaugeWindow
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.GaussianGeometricSumBounds

/-! A geometric cutoff tail for the actual damped holomorphic series.
The bound depends only on the retained paired cutoff, uniformly in
the rational coordinates of the band, the phase clock, and the size of
the extended window. -/

set_option autoImplicit false
set_option maxHeartbeats 300000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiGaugeTail

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded radius_represents radius_numerator_norm subst_radiusPoint)
open GaussianExponentialReference (unit_monotone)
open GaussianGeometricSumBounds (decay sum_bound_on)
open GaussianRationalFiniteSum (sum sum_canonical multiplyBody)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalLowerBounds (lower lower_from_representation cancel_bounded_product)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalReciprocal (bound_congr bounded_product)
open GaussianRationalSyntheticDivision (qsub_congr qadd_sub_cancel)
open MetricTactics (bounded_sum_same)
open QSumTactics (qsum_split_of_eq qsum_read_mul_left qsum_compile_mul_left)
open TerminalVacuumJacobiGaugeDecay (rowCap sample_decay subst_rowCap)
open TerminalVacuumJacobiGaugeWindow (holomorphicBody holomorphicWindow holomorphicData subst_holomorphicData holomorphic_body_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem cap_positive : Γ ⊢[PRAAx] le one (rowCap : PTm n) :=
  Common.one_le_mul _ _ (by ipra_le!) (GaussianFactorBudget.power_positive _ _ (by ipra_le!))

private theorem scalar_lower : Γ ⊢[PRAAx] lower (radiusPoint one (rowCap : PTm n)) one rowCap := by
  have h := cap_positive (Γ := Γ)
  exact lower_from_representation _ _ _ _ _ h h (radius_represents one _ h)
    (le_congr (by ipra_ring)
      ((by ipra_ring : Γ ⊢[PRAAx] rowCap*rowCap ≐ rowCap*rowCap*(one*one)).eqTrans
        (congrMul (.eqRefl _) (radius_numerator_norm one).eqSymm))
      (le_refl _))

private theorem geometric_power (K i : PTm n) :
    Γ ⊢[PRAAx] le (pw (num 8) K*pw (num 8) i) (unit (num 6*(K+i))) := by
  have eight : Γ ⊢[PRAAx] num 8 ≐ pw two (num 3) := (pw_numeral 2 3).eqSymm
  have e := (pw_add (num 8) K i).eqSymm.eqTrans
    ((congrAp2 powF (.eqRefl (K+i)) eight).eqTrans (pw_pow two (num 3) (K+i)))
  exact le_congr e.eqSymm (.eqRefl _) (unit_monotone (by ipra_le!))

/-- Extending the literal paired series from K to K+L changes it by at
most 8·rowCap/(7·8^K) at the paid Gaussian clock. -/
theorem cutoff_tail (p q N c e H K L : PTm n) (a b : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (he : Γ ⊢[PRAAx] le one e) (scale : Γ ⊢[PRAAx] le e c)
    (hK : Γ ⊢[PRAAx] le (num 8) K) (late : Γ ⊢[PRAAx] le (num 6*(K+L)) q) :
    Γ ⊢[PRAAx] distanceBounded
      (holomorphicWindow p q N c e H (K+L) a b) (holomorphicWindow p q N c e H K a b)
      (num 8*rowCap) (num 7*pw (num 8) K) := by
  let D := pw (num 8) K
  let S : PTm n := radiusPoint one rowCap
  let x := holomorphicData p q N c e H a b
  let f := offB holomorphicBody
  let y := pairT K x
  have hD : Γ ⊢[PRAAx] le one D := GaussianFactorBudget.power_positive _ _ (by ipra_le!)
  have hC := cap_positive (Γ := Γ)
  have rows : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift L) ⟶
      decay (multiplyBody f) (var 0) (Syn.shift (pairT S y)) (Syn.shift D)) := by
    ipra_enter [hi] with [hN,he,scale,hK,late] using
      [S,y,x,D,subst_radiusPoint,subst_holomorphicData,subst_rowCap,pw]
    ipra_scope i sh Δ
    let j := sh K+i
    let w := fun (z : ZT n) => z.subst (fun t => var t.succ)
    let x' := holomorphicData (sh p) (sh q) (sh N) (sh c) (sh e) (sh H) (w a) (w b)
    let R := unit (num 6*j)
    let A : PTm (n+1) := radiusPoint one rowCap
    let U := pw (num 8) (sh K)*pw (num 8) i
    have hU : Δ ⊢[PRAAx] le one U := Common.one_le_mul _ _
      (GaussianFactorBudget.power_positive _ _ (by ipra_le!)) (GaussianFactorBudget.power_positive _ _ (by ipra_le!))
    have hR := unit_positive (Γ := Δ) (num 6*j)
    have hl := le_trans hK (le_add_right (sh K) i)
    have qc := le_trans (mul_le_mul_left (num 6) (add_le_add_left (sh K) (le_of_lt hi))) late
    have signed (back : Bool) := sample_decay back (sh p) (sh q) (sh N) (sh c) (sh e) (sh H) j
      (w a) (w b) hN he scale hl qc
    have row := bounded_sum_same hR (signed false) (signed true)
    have cut := (inst2_offB_pair (Γ := Δ) holomorphicBody i (sh K) x').eqTrans
      (holomorphic_body_at (sh p) (sh q) (sh N) (sh c) (sh e) (sh H) j (w a) (w b))
    have rc := cap_positive (Γ := Δ)
    have cap : Δ ⊢[PRAAx] bounded (inst2 f i (pairT (sh K) x')) rowCap R := bound_congr cut.eqSymm (by unfold rowCap; ipra_ring) (.eqRefl _) row
    have factor := bounded_product _ _ _ _ _ _ rc hR (radius_bounded one _ rc) cap
    have paid : Δ ⊢[PRAAx] le ((one*rowCap)*U) (one*(rowCap*R)) :=
      le_congr (by unfold U; ipra_ring) (by unfold R; ipra_ring) (mul_le_mul_left rowCap (geometric_power (sh K) i))
    have read := qsum_read_mul_left (Γ := Δ) f A i (pairT (sh K) x') (.eqRefl _)
    exact bound_congr read.eqSymm (.eqRefl _) (.eqRefl _)
      (bounded_radius_mono _ _ _ _ _ (Common.one_le_mul _ _ rc hR) hU paid factor)
  have folded := sum_bound_on (multiplyBody f) L (pairT S y) D hD rows
  have product := bound_congr ((qsum_compile_mul_left S f L y (.eqRefl _)).eqSymm.eqTrans
    (qmul_commutative S (sum f L y))) (.eqRefl _) (.eqRefl _) folded
  have hJ : Γ ⊢[PRAAx] le one (num 7*D) := Common.one_le_mul _ _ (by ipra_le!) hD
  have tail := cancel_bounded_product (sum f L y) S _ _ _ (sum_canonical f L y) hJ hC scalar_lower product
  have split := qsum_split_of_eq holomorphicBody (Γ := Γ) (x := x) (.eqRefl (K+L))
  have read := (qsub_congr split (.eqRefl _)).eqTrans (qadd_sub_cancel (sum holomorphicBody K x) (sum f L y)
    (sum_canonical f L y))
  exact bound_congr read.eqSymm (.eqRefl _) (.eqRefl _) tail

#print axioms cutoff_tail

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiGaugeTail
