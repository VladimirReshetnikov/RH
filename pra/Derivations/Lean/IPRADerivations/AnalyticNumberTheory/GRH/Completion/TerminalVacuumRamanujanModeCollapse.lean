import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumRamanujanModeMatrix
import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Phases.CharacterAdditiveCycleCancellation
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaGaussParseval

/-! At a primitive target phase the modeled projector has a single
nonvanishing additive cycle, with exact total weight P. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumRamanujanModeCollapse

open_ipra
open LeanProofs.IPRA.Analysis
open CharacterAdditiveCycleCancellation (additiveCycle row_at identity_additive_cycle nonidentity_additive_cycle_bound)
open CharacterRootObservation (rootSample_canonical)
open CharacterRootPhaseCutoffs (phasePrecisionFloor subst_phasePrecisionFloor)
open CharacterRootSeparation (separationPrecision)
open GaussianCoefficientNameBounds (unit unit_positive subst_unit)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono_same)
open GaussianRationalFiniteSum (sum multiplyBody multiply_body_at sum_multiply)
open GaussianRationalFubini (row row_entry rowFirst row_sum_at)
open GaussianRationalHorner (qmul qmul_canonical subst_qmul)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalMonicReconstruction (spike spikeBody spikeData spikeSum spike_hit spike_miss spike_body_at spike_sum
  active_on subst_spikeData)
open GaussianRationalNaturalScale (naturalPoint subst_naturalPoint natScale_congr natScale_one_canonical)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalPowerDifference (distance_refl_zero)
open GaussianRationalReciprocal (bounded_product_one_left)
open QSumTactics (qsum_distance_bounded)
open GaussianRationalSyntheticDivision (qmul_congr)
open TerminalVacuumCyclotomicPowers (cap)
open TerminalVacuumRamanujanModeArithmetic (offset subst_offset diagonal_frequency off_diagonal_frequency)
open TerminalVacuumRamanujanModeMatrix (data subst_data matrix matrix_at)
open TerminalVacuumRamanujanModeProduct (mode subst_mode factor subst_factor factor_bound mask)
open TerminalVacuumRamanujanSchedule (charge subst_charge)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def impulse (p P A i : PTm n) := qmul (naturalPoint P) (mode p P (succ A) i)

def rowBudget (P : PTm n) := cap*charge P

ipra_subst impulse [subst_qmul,subst_naturalPoint,subst_mode]
ipra_subst rowBudget [subst_charge,cap,PTm.subst_num,pw,subst_ap2]

private theorem cycle_row (p P A i j : PTm n) :
    Γ ⊢[PRAAx] row (matrix true) j P (data p P A i) ≐
      qmul (factor p P i j) (additiveCycle p P (offset P A j)) := by
  let b := CharacterAdditiveCycleCancellation.body
  let v := factor p P i j
  let x := CharacterAdditiveCycleCancellation.data p P (offset P A j)
  refine (?_ : Γ ⊢[PRAAx] _ ≐ sum (multiplyBody b) P (pairT v x)).eqTrans (sum_multiply b v P x)
  ipra_qsum_congr [_hk] using [v,x,b,subst_data,subst_factor,subst_offset,CharacterAdditiveCycleCancellation.subst_data]
  ipra_scope k sh Δ
  have left := matrix_at (Γ := Δ) true (sh p) (sh P) (sh A) (sh i) (sh j) k
  simpa only [Δ,k,sh,Syn.shift] using
    left.eqTrans (qmul_congr (.eqRefl _)
      (row_at (sh p) (sh P) (offset (sh P) (sh A) (sh j)) k).eqSymm)

private theorem diagonal (p P A i j : PTm n) (hP : Γ ⊢[PRAAx] le one P)
    (cop : Γ ⊢[PRAAx] gcd (succ A) P ≐ one) (eq : Γ ⊢[PRAAx] j ≐ A) :
    Γ ⊢[PRAAx] row (matrix true) j P (data p P A i) ≐ impulse p P A i := by
  have equal : Γ ⊢[PRAAx] factor p P i j ≐ factor p P i A := by
    ipra_congr (factor (var 0) (var 1) (var 2) (var 3) : PTm 4)
      with [.eqRefl p,.eqRefl P,.eqRefl i,eq] using [subst_factor]
  have unitFactor : Γ ⊢[PRAAx] factor p P i A ≐ mode p P (succ A) i :=
    (natScale_congr (eqb_of_eq cop) (.eqRefl _)).eqTrans (natScale_one_canonical _ (rootSample_canonical _ _ _))
  have cyc := identity_additive_cycle p P (offset P A j) hP (diagonal_frequency P A j hP eq)
  exact (cycle_row p P A i j).eqTrans
    ((qmul_congr (equal.eqTrans unitFactor) cyc).eqTrans (qmul_commutative _ _))

private theorem impulse_row (p P A i j t : PTm n) (hP : Γ ⊢[PRAAx] le one P)
    (hA : Γ ⊢[PRAAx] lt A P) (hj : Γ ⊢[PRAAx] lt j P)
    (cop : Γ ⊢[PRAAx] gcd (succ A) P ≐ one)
    (sep : Γ ⊢[PRAAx] le (separationPrecision P) t)
    (late : Γ ⊢[PRAAx] le (phasePrecisionFloor t) p) :
    Γ ⊢[PRAAx] distanceBounded (row (matrix true) j P (data p P A i))
      (spike A (impulse p P A i) j) (rowBudget P) (unit t) := by
  let U := impulse p P A i
  ipra_cases (eq_or_ne j A) as [hit,off] with [hP,hA,hj,cop,sep,late]
  · exact distance_congr (diagonal p P A i j hP cop hit).eqSymm (spike_hit A U j hit).eqSymm
      (.eqRefl _) (.eqRefl _)
      (distance_radius_mono_same (unit_positive t) (zero_le _) (distance_refl_zero U _ (unit_positive t)))
  · have freq := off_diagonal_frequency P A j hP hA hj off
    have cyc := nonidentity_additive_cycle_bound p P (offset P A j) t hP freq sep late
    have prod := bounded_product_one_left (unit_positive t) (factor_bound p P i j hP) cyc
    exact distance_congr (cycle_row p P A i j).eqSymm (spike_miss A U j off).eqSymm
      (.eqRefl _) (.eqRefl _) (MetricTactics.distance_zero_of_bounded (unit_positive t) prod)

/-- Each primitive target phase keeps exactly the original input
phase, times P, with a uniform explicit finite cycle error. -/
theorem modeled_total (p P A i t : PTm n) (hP : Γ ⊢[PRAAx] le one P)
    (hA : Γ ⊢[PRAAx] lt A P) (cop : Γ ⊢[PRAAx] gcd (succ A) P ≐ one)
    (sep : Γ ⊢[PRAAx] le (separationPrecision P) t)
    (late : Γ ⊢[PRAAx] le (phasePrecisionFloor t) p) :
    Γ ⊢[PRAAx] distanceBounded (rowFirst (matrix true) P P (data p P A i))
      (impulse p P A i) (P*rowBudget P) (unit t) := by
  let U := impulse p P A i
  have comp : Γ ⊢[PRAAx] distanceBounded (rowFirst (matrix true) P P (data p P A i))
      (spikeSum A U P) (P*rowBudget P) (unit t) := by
    unfold spikeSum
    apply qsum_distance_bounded _ _ _ _ _ _ _ (unit_positive t)
    ipra_enter [hj] with [hP,hA,sep,late] using [U,subst_impulse,subst_data,subst_spikeData,
      subst_phasePrecisionFloor,subst_unit,subst_rowBudget,TwistThetaGaussParseval.subst_separation_precision,
      LeanProofs.IPRA.AnalyticNumberTheory.SievePairSum.subst_gcd',one]
    ipra_scope j sh Δ
    let y := data (sh p) (sh P) (sh A) (sh i)
    have unitAct : Δ ⊢[PRAAx] gcd (succ (sh A)) (sh P) ≐ one := by
      simpa only [Δ,sh,Fm.shift,Fm.subst_eq,LeanProofs.IPRA.AnalyticNumberTheory.SievePairSum.subst_gcd',
        Syn.shift,PTm.subst_succ,one,PTm.subst_zero] using cop.shift.wk
    simpa only [U,y,j,sh,Syn.shift,GaussianRationalFubini.row_sum_body_at] using
      distance_congr (row_sum_at (matrix true) j (sh P) y).eqSymm
        (spike_body_at (sh A) (impulse (sh p) (sh P) (sh A) (sh i)) j).eqSymm (.eqRefl _) (.eqRefl _)
        (impulse_row (sh p) (sh P) (sh A) (sh i) j (sh t) hP hA hj unitAct sep late)
  exact distance_congr (.eqRefl _) ((spike_sum A U P (qmul_canonical _ _)).eqTrans (active_on A U P hA))
    (.eqRefl _) (.eqRefl _) comp

#print axioms modeled_total

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumRamanujanModeCollapse
