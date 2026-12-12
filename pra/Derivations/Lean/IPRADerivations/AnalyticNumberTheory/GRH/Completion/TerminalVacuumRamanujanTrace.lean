import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumRamanujanColumn
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumRamanujanSchedule
import IPRADerivations.Analysis.Names.Order.GaussianFastValueCut
import IPRADerivations.Analysis.Names.Scaling.GaussianNamedNaturalScale
import IPRADerivations.Analysis.RationalArithmetic.Powers.GaussianPowers.GaussianRationalRoundedPower

/-! A finite arithmetic Ramanujan trace and its cofinal observation
on the literal cyclotomic unit rows. This computes the relative trace
of a power once the chosen Galois labels are identified with those rows. -/

set_option autoImplicit false
set_option maxHeartbeats 330000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumRamanujanTrace

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Mobius (muP muN mu_parts_le_one)
open LeanProofs.IPRA.Signum (sg sg_zero)
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono_one)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_radius_mono_same)
open GaussianRationalFubini (column columnFirst)
open GaussianRationalHorner (qzero)
open GaussianRationalMetric (distanceBounded qsub)
open GaussianRationalNaturalScale (naturalPoint natScale_as_product natural_point_mul natural_point_zero subst_naturalPoint)
open GaussianRationalPowerDifference (distance_refl_zero)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRationalFiniteSum (sum)
open GaussianFastValueCut (distance_difference_same)
open JacobiCoprimeMobius (coefficient subst_coefficient positiveMobius negativeMobius)
open TerminalVacuumRamanujanMobius (matrix trace data subst_data divisor_expansion)
open TerminalVacuumRamanujanCycle (amount subst_amount fitting_divisor comparison)
open TerminalVacuumRamanujanSchedule (charge charge_mono errorBits phase paid)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def mobius (positive : Bool) : PTm 2 := if positive then positiveMobius else negativeMobius

def contribution (positive : Bool) (P k d : PTm n) := coefficient (mobius positive) P d * amount (quo P d) k

def partBody (positive : Bool) : PTm 2 :=
  contribution positive (fstT (var 1)) (sndT (var 1)) (var 0)

def part (positive : Bool) (P k : PTm n) := ap2 (sumF (partBody positive)) (succ P) (pairT P k)

def signed (P k : PTm n) : ZT n := ⟨part true P k,part false P k⟩

ipra_subst contribution [subst_coefficient,subst_amount]
ipra_subst part
ipra_subst signed [ZT.subst,subst_part]

/-- Read the exact integer term of either Möbius fold. -/
theorem part_at (side : Bool) (P k d : PTm n) :
    Γ ⊢[PRAAx] inst2 (partBody side) d (pairT P k) ≐ contribution side P k d := by
  ipra_eval [partBody,subst_contribution]

private theorem coefficient_cap (side : Bool) (P d : PTm n) :
    Γ ⊢[PRAAx] le (coefficient (mobius side) P d) one := by
  have cap := mu_parts_le_one (Γ := Γ) (succ P) d
  have mask := Common.mul_le_mul (Γ := Γ) (Common.sg_le_one d) (Common.eqb_le_one (rem P d) zero)
  have bound : Γ ⊢[PRAAx] le (inst2 (mobius side) d (succ P)) one := by
    cases side
    · have read : Γ ⊢[PRAAx] inst2 (mobius false) d (succ P) ≐ muN (succ P) d := by
        simpa [mobius,negativeMobius,inst2] using (Prf.eqRefl (Γ := Γ) (Ax := PRAAx) (muN (succ P) d))
      exact le_congr read.eqSymm (.eqRefl one) (le_trans (le_add_left _ _) cap)
    · have read : Γ ⊢[PRAAx] inst2 (mobius true) d (succ P) ≐ muP (succ P) d := by
        simpa [mobius,positiveMobius,inst2] using (Prf.eqRefl (Γ := Γ) (Ax := PRAAx) (muP (succ P) d))
      exact le_congr read.eqSymm (.eqRefl one) (le_trans (le_add_right _ _) cap)
  unfold coefficient
  exact le_congr (.eqRefl _) ((Common.mul_one_right (one*one)).eqTrans (one_mul one))
    (Common.mul_le_mul mask bound)

theorem coefficient_zero_index (side : Bool) (P d : PTm n) (hd : Γ ⊢[PRAAx] d ≐ zero) :
    Γ ⊢[PRAAx] coefficient (mobius side) P d ≐ zero := by
  unfold coefficient
  have zeroMask := (congrMul ((Common.congrSg hd).eqTrans sg_zero) (.eqRefl (eqb (rem P d) zero))).eqTrans
    (zero_mul _)
  exact (congrMul zeroMask (.eqRefl _)).eqTrans (zero_mul _)

theorem coefficient_nondivisor (side : Bool) (P d : PTm n) (hd : Γ ⊢[PRAAx] neg (rem P d ≐ zero)) :
    Γ ⊢[PRAAx] coefficient (mobius side) P d ≐ zero := by
  unfold coefficient
  have zeroMask := (congrMul (.eqRefl (LeanProofs.IPRA.Signum.sg d)) (eqb_of_ne hd)).eqTrans (mul_zero _)
  exact (congrMul zeroMask (.eqRefl _)).eqTrans (zero_mul _)

private theorem column_error (side : Bool) (p P k d t : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (late : Γ ⊢[PRAAx] le (phase P t) p) :
    Γ ⊢[PRAAx] distanceBounded (column (matrix (mobius side)) d P (data p P k))
      (naturalPoint (contribution side P k d)) (charge P) (unit (errorBits P t)) := by
  let s := errorBits P t
  let f := mobius side
  let F := quo P d
  let w := coefficient f P d
  let u := unit s
  have hu := unit_positive (Γ := Γ) s
  have vanish {Δ : List (Fm PTm n)} (hz : Δ ⊢[PRAAx] w ≐ zero) :
      Δ ⊢[PRAAx] distanceBounded (column (matrix f) d P (data p P k))
        (naturalPoint (contribution side P k d)) (charge P) u := by
    have zero := TerminalVacuumRamanujanColumn.zero_column f p P k d hz
    have val : Δ ⊢[PRAAx] naturalPoint (contribution side P k d) ≐ qzero := by
      change Δ ⊢[PRAAx] naturalPoint (w*amount F k) ≐ qzero
      refine Prf.eqTrans ?_ natural_point_zero
      ipra_congr (naturalPoint (var 0) : PTm 1)
        with [(congrMul hz (.eqRefl (amount F k))).eqTrans (zero_mul _)] using [subst_naturalPoint]
    have near : Δ ⊢[PRAAx] distanceBounded qzero qzero (charge P) u :=
      distance_radius_mono_same (unit_positive s) (zero_le (charge P))
        (distance_refl_zero qzero u (unit_positive s))
    exact distance_congr zero.eqSymm val.eqSymm (.eqRefl _) (.eqRefl _) near
  refine .orE (zero_or_succ d) ?_ ?_
  · exact vanish (coefficient_zero_index side P d Prf.hyp0)
  · let Δ := (d ≐ succ (pred d)) :: Γ
    have hd : Δ ⊢[PRAAx] le one d := Order.zero_lt_of_eq_succ Prf.hyp0
    refine .orE (eq_or_ne (rem P d) zero) ?_ ?_
    · let Ω := (rem P d ≐ zero) :: Δ
      have he : Ω ⊢[PRAAx] rem P d ≐ zero := Prf.hyp0
      have fits := fitting_divisor P d hP.wk.wk hd.wk he
      have separation := (paid F P t fits.andE₂.andE₁).andE₁
      have cycle := comparison p P F d k s fits.andE₁ hd.wk fits.andE₂.andE₂ separation late.wk.wk
      have coeff := bounded_radius_mono_one (coefficient_cap (Γ := Ω) side P d)
        (GaussianNamedNaturalScale.natural_point_bound w)
      have action := distance_mul_left_one hu.wk.wk coeff cycle
      have read := (TerminalVacuumRamanujanColumn.active f p P k d hP.wk.wk hd.wk he).eqTrans
        (natScale_as_product w (TerminalVacuumRamanujanCycle.divisorCycle p P F d k))
      have point := natural_point_mul (Γ := Ω) w (amount F k)
      have scaled := distance_congr read.eqSymm point (.eqRefl _) (.eqRefl _) action
      exact distance_radius_mono_same hu.wk.wk (charge_mono fits.andE₂.andE₁) (by
        exact distance_congr (.eqRefl _) (.eqRefl _) (one_mul _) (.eqRefl _) scaled)
    · exact vanish (coefficient_nondivisor side P d Prf.hyp0)

private theorem part_error (side : Bool) (p P k t : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (late : Γ ⊢[PRAAx] le (phase P t) p) :
    Γ ⊢[PRAAx] distanceBounded (columnFirst (matrix (mobius side)) P (succ P) (data p P k))
      (naturalPoint (part side P k)) (succ P*charge P) (unit (errorBits P t)) := by
  let s := errorBits P t
  let C := charge P
  let x := pairT P k
  let basis := partBody side
  have values := SpreadClassMass.count (Γ := Γ) basis (succ P) x
  refine distance_congr (.eqRefl _) values (.eqRefl _) (.eqRefl _) ?_
  ipra_qsum_dist C (unit s) [_hi] with [hP,late] using [s,C,x,basis,subst_data,one,TerminalVacuumRamanujanSchedule.subst_phase,
    TerminalVacuumRamanujanSchedule.subst_errorBits,TerminalVacuumRamanujanSchedule.subst_charge,
    GaussianCoefficientNameBounds.subst_unit]
  let S (v : PTm n) := Syn.shift v
  let d : PTm (n+1) := var 0
  let Δ := lt d (succ (S P)) :: Γ.map Fm.shift
  have row := column_error side (S p) (S P) (S k) d (S t) hP late
  have equal : Δ ⊢[PRAAx] inst2 (SpreadClassMass.lift basis) d (pairT (S P) (S k)) ≐
      naturalPoint (contribution side (S P) (S k) d) := by
    rw [SpreadClassMass.lift_at]
    ipra_congr (naturalPoint (var 0) : PTm 1) with [part_at side (S P) (S k) d] using [subst_naturalPoint]
  exact distance_congr (.eqRefl _) equal.eqSymm (.eqRefl _) (.eqRefl _) row

/-- At any sufficiently late phase precision the sampled trace is
within 2^-t of the signed integer Möbius divisor sum. -/
theorem observed_at (p P k t : PTm n) (hP : Γ ⊢[PRAAx] le one P)
    (late : Γ ⊢[PRAAx] le (phase P t) p) :
    Γ ⊢[PRAAx] distanceBounded (trace p P k)
      (qsub (naturalPoint (part true P k)) (naturalPoint (part false P k))) one (unit t) := by
  let s := errorBits P t
  let E := succ P*charge P
  have hU := unit_positive (Γ := Γ) s
  have plus := part_error true p P k t hP late
  have minus := part_error false p P k t hP late
  have both := distance_difference_same _ _ _ _ E E (unit s) hU plus minus
  have value := divisor_expansion p P k hP
  have comparison := distance_congr value.eqSymm (.eqRefl _) (.eqRefl (E+E)) (.eqRefl _) both
  have pay : Γ ⊢[PRAAx] le ((E+E)*unit t) (one*unit s) :=
    le_congr (by dsimp only [E]; ipra_ring) (one_mul _).eqSymm ((paid P P t (le_refl P)).andE₂)
  exact distance_radius_mono _ _ _ _ _ _ hU (unit_positive t) pay comparison

/-- Specialize the sampled trace estimate to its computed phase clock. -/
theorem observed (P k t : PTm n) (hP : Γ ⊢[PRAAx] le one P) :
    Γ ⊢[PRAAx] distanceBounded (trace (phase P t) P k)
      (qsub (naturalPoint (part true P k)) (naturalPoint (part false P k))) one (unit t) :=
  observed_at (phase P t) P k t hP (le_refl _)

#print axioms observed_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumRamanujanTrace
