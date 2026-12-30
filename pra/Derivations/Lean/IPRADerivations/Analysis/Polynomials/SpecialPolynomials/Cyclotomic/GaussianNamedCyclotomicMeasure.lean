import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.GaussianCyclotomicBox
import IPRADerivations.Analysis.Polynomials.Evaluation.NamedValues.GaussianGeneralPolynomialValueName
import IPRADerivations.Analysis.Trigonometry.Cyclic.ExponentialRoots.TerminalVacuumJacobiPhaseName

/-! # Common samples for named primitive phase measurements

The polynomial normalizer selects the coefficient clock without using
the evaluation point. Each phase name then uses the same second clock.
Thus one query evaluates one literal polynomial at every primitive node.
The equivalent linear forms may still use independent clocks. -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.GaussianNamedCyclotomicMeasure

open_ipra

open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.AnalyticNumberTheory
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open Totient (phi)
open ReducedResidues (label subst_label)
open CharacterRootPhaseCutoffs (phasePrecisionFloor subst_phasePrecisionFloor)
open TerminalVacuumCyclotomicPrimitiveNodes (nodes node_at subst_nodes)
open TerminalVacuumJacobiPhaseName (snapshot)
open TerminalVacuumCyclotomicPowers (cap)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianGeneralPolynomialSamples (sample subst_sample)
open GaussianGeneralPolynomialValueName (exponent subst_exponent nameData subst_nameData name_observation)
open GaussianNameEquivalence (crossEquivalent subst_crossEquivalent cross_at)
open GaussianNamedFiniteProductFamily (regularRows radius subst_regularRows subst_radius)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono)
open GaussianRationalHorner (evaluate subst_evaluate horner_canonical canonical_unique positive_product)
open GaussianRationalL1 (raw_den_positive raw_represents)
open GaussianFastValueCut (recode recode_canonical recode_represents)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def phaseClock (s : PTm n) := phasePrecisionFloor (snapshot s)

def valueF (a : PR 3) := GaussianGeneralPolynomialValueName.nameF a TerminalVacuumJacobiPhaseName.nameF

def point (P j : PTm n) := TerminalVacuumJacobiPhaseName.data P (label P j)

def measurement (a : PR 3) (f g : PR 2) (t u : PTm 2) (N x y H P d U z j : PTm n) : Fm PTm n :=
  regularRows g u N y ⋏ le (radius g u N y) H ⋏
    crossEquivalent (valueF a) (GaussianNamedLinearForm.nameF f g t u)
      (nameData a d U z (point P j)) (GaussianNamedLinearForm.data N x y)

def measurements (a : PR 3) (f g : PR 2) (t u w : PTm 2) (N x y H P d U z : PTm n) : Fm PTm n :=
  .all (lt (var 0) (phi (Syn.shift P)) ⟶ measurement a f g t u (Syn.shift N) (Syn.shift x)
    (inst2 w (var 0) (Syn.shift y)) (Syn.shift H) (Syn.shift P) (Syn.shift d) (Syn.shift U)
    (Syn.shift z) (var 0))

ipra_subst phaseClock [snapshot,GaussianFastValueCut.subst_exponent,
  CharacterRootPhaseCutoffs.productBudget,subst_phasePrecisionFloor]
ipra_subst point [TerminalVacuumJacobiPhaseName.subst_data,subst_label]
ipra_subst measurement [subst_regularRows,subst_radius,subst_crossEquivalent,subst_nameData,
  subst_point,GaussianNamedLinearForm.subst_data]
ipra_subst measurements [Syn.shift_subst,Syn.subst_shift,subst_measurement,phi,subst_ap2]

theorem late (a : PR 3) (d U z q : PTm n) :
    Γ ⊢[PRAAx] le q (phaseClock (exponent a d U z q)) :=
  le_trans (le_add_right q _) (le_trans (le_add_right _ _) (le_add_right _ _))

theorem phase_at (P s j : PTm n) (hj : Γ ⊢[PRAAx] lt j (phi P)) :
    Γ ⊢[PRAAx] ap2 TerminalVacuumJacobiPhaseName.nameF s (point P j) ≐
      entry (nodes (phaseClock s) P) j :=
  (TerminalVacuumJacobiPhaseName.name_at P (label P j) s).eqTrans
    (node_at (phaseClock s) P j hj).eqSymm

/-- A common disk for every place gives a common normalization modulus. -/
theorem value_fast (a : PR 3) (P d z j : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (hj : Γ ⊢[PRAAx] lt j (phi P))
    (ha : Γ ⊢[PRAAx] GaussianGeneralCoefficientNames.generalCN a d z) :
    Γ ⊢[PRAAx] GaussianEuclideanDistanceName.pointCN (valueF a) (nameData a d cap z (point P j)) := by
  have reg := TerminalVacuumJacobiPhaseName.point_name P (label P j) hP
    (le_of_lt (ReducedResidues.below P j hj))
  refine GaussianGeneralPolynomialValueName.name_fast a _ d cap z _ ha reg ?_
    (pw_one_le (Common.one_le_succ two) (num 8))
  unfold GaussianRootApproximationWitness.pointBounds
  ipra_enter with [hP,hj] using [subst_point,phi,subst_ap2,cap,pw,PTm.subst_num]
  ipra_scope s sh Δ shifting [P,j]
  exact GaussianRationalReciprocal.bound_congr (phase_at P' s j' hj).eqSymm (.eqRefl _) (.eqRefl _)
    (TerminalVacuumCyclotomicPrimitiveNodes.node_bound (phaseClock s) P' j' hP hj)

/-- The evaluation is canonical, so the outer normalizer leaves its code unchanged. -/
theorem value_at (a : PR 3) (P d U z q j : PTm n) (hj : Γ ⊢[PRAAx] lt j (phi P)) :
    Γ ⊢[PRAAx] ap2 (valueF a) q (nameData a d U z (point P j)) ≐
      evaluate (sample a d (exponent a d U z q) z) (entry (nodes (phaseClock (exponent a d U z q)) P) j) := by
  let s := exponent a d U z q
  let C := sample a d s z
  let root := ap2 TerminalVacuumJacobiPhaseName.nameF s (point P j)
  let v := evaluate C root
  have fixed : Γ ⊢[PRAAx] recode v ≐ v :=
    canonical_unique _ _ _ _ (recode_canonical v) (horner_canonical C root _)
      (raw_den_positive v) (recode_represents v) (raw_represents v)
  have phase := phase_at P s j hj
  exact (name_observation a TerminalVacuumJacobiPhaseName.nameF d U z (point P j) q).eqTrans
    (fixed.eqTrans (GaussianRationalTranslation.evaluate_congr (.eqRefl C) phase))

theorem place (a : PR 3) (f g : PR 2) (t u : PTm 2) (N x y H P d U z q j r : PTm n)
    (hj : Γ ⊢[PRAAx] lt j (phi P)) (h : Γ ⊢[PRAAx] measurement a f g t u N x y H P d U z j) :
    Γ ⊢[PRAAx] GaussianCyclotomicBox.observation f g t u N x y H
      (evaluate (sample a d (exponent a d U z q) z) (entry (nodes (phaseClock (exponent a d U z q)) P) j)) r := by
  refine .andI h.andE₁ (.andI h.andE₂.andE₁ ?_)
  refine distance_congr (value_at a P d U z q j hj) (.eqRefl _) (.eqRefl _) (.eqRefl _) ?_
  refine distance_radius_mono _ _ _ _ _ _
    (positive_product _ _ (unit_positive q) (unit_positive r)) (le_refl one) ?_
    (cross_at _ _ _ _ q r h.andE₂.andE₂)
  exact le_congr (by ipra_ring) (by ipra_ring)
    (add_le_add₂ (mul_le_mul_left (unit q) (unit_positive r))
      (mul_le_mul_right (unit r) (unit_positive q)))

/-- Simultaneous measurements with an arbitrary choice of linear-form clocks. -/
theorem observations (a : PR 3) (f g : PR 2) (t u w k : PTm 2) (N x y H P d U z q : PTm n)
    (h : Γ ⊢[PRAAx] measurements a f g t u w N x y H P d U z) :
    Γ ⊢[PRAAx] GaussianCyclotomicBox.observations f g t u w k N x y H
      (sample a d (exponent a d U z q) z) (nodes (phaseClock (exponent a d U z q)) P) (phi P) := by
  unfold GaussianCyclotomicBox.observations
  ipra_enter [hj] using [GaussianCyclotomicBox.subst_observation,subst_inst2,
    subst_evaluate,subst_sample,subst_entry,subst_nodes,subst_exponent,subst_phaseClock,phi,subst_ap2]
  ipra_scope j sh Δ shifting [N,x,y,H,P,d,U,z,q]
  refine place a f g t u N' x' (inst2 w j y') H' P' d' U' z' q' j (inst2 k j y') hj ?_
  exact Prf.impE h.allOpen.wk hj

/-! ## Fixed families of measuring rows

For each polynomial slot and each primitive phase the inverse map uses
a fixed row of weights. Summing their radii once gives a bound uniform
in the input vector, the selected slot and the shell. -/

private def phaseBody (g : PR 2) (u w : PTm 2) : PTm 2 :=
  radius g u (fstT (var 1)) (inst2 w (var 0) (sndT (var 1)))

def phaseSum (g : PR 2) (u w : PTm 2) (N m y : PTm n) :=
  ap2 (sumF (phaseBody g u w)) m (pairT N y)

private def slotBody (g : PR 2) (u w v : PTm 2) : PTm 2 :=
  phaseSum g u w (fstT (var 1)) (fstT (sndT (var 1))) (inst2 v (var 0) (sndT (sndT (var 1))))

def budget (g : PR 2) (u w v : PTm 2) (N m K Y : PTm n) :=
  ap2 (sumF (slotBody g u w v)) K (pairT N (pairT m Y))

ipra_subst phaseSum
ipra_subst budget

theorem radius_le_budget (g : PR 2) (u w v : PTm 2) (N m K Y i j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i K) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] le (radius g u N (inst2 w j (inst2 v i Y))) (budget g u w v N m K Y) := by
  let y := inst2 v i Y
  have a : Γ ⊢[PRAAx] inst2 (phaseBody g u w) j (pairT N y) ≐ radius g u N (inst2 w j y) := by
    ipra_eval [phaseBody,subst_radius,subst_inst2]
    exact congrAp2 _ (.eqRefl N) (congrInst2 w (.eqRefl j) (snd_pair N y))
  have b : Γ ⊢[PRAAx] inst2 (slotBody g u w v) i (pairT N (pairT m Y)) ≐
      phaseSum g u w N m (inst2 v i Y) := by
    ipra_eval [slotBody,subst_phaseSum,subst_inst2]
    have last := (congrSnd (Γ := Γ) (snd_pair N (pairT m Y))).eqTrans (snd_pair m Y)
    exact congrAp2 _ (.eqRefl m) (congrPairT (.eqRefl N) (congrInst2 v (.eqRefl i) last))
  exact le_trans (le_congr a (.eqRefl _) (term_le_sum (phaseBody g u w) (x := pairT N y) hj))
    (le_congr b (.eqRefl _) (term_le_sum (slotBody g u w v) (x := pairT N (pairT m Y)) hi))

def identities (a : PR 3) (f g : PR 2) (t u w : PTm 2) (N x y P d U z : PTm n) : Fm PTm n :=
  .all (lt (var 0) (phi (Syn.shift P)) ⟶
    let row := inst2 w (var 0) (Syn.shift y)
    regularRows g u (Syn.shift N) row ⋏
    crossEquivalent (valueF a) (GaussianNamedLinearForm.nameF f g t u)
      (nameData a (Syn.shift d) (Syn.shift U) (Syn.shift z) (point (Syn.shift P) (var 0)))
      (GaussianNamedLinearForm.data (Syn.shift N) (Syn.shift x) row))

ipra_subst identities [Syn.shift_subst,Syn.subst_shift,phi,subst_ap2,subst_regularRows,subst_crossEquivalent,
  subst_nameData,subst_point,GaussianNamedLinearForm.subst_data]

theorem measurements_of_identities (a : PR 3) (f g : PR 2) (t u w v : PTm 2) (N x Y K i P d U z : PTm n)
    (hi : Γ ⊢[PRAAx] lt i K)
    (h : Γ ⊢[PRAAx] identities a f g t u w N x (inst2 v i Y) P d U z) :
    Γ ⊢[PRAAx] measurements a f g t u w N x (inst2 v i Y) (budget g u w v N (phi P) K Y) P d U z := by
  unfold measurements
  ipra_enter [hj] with [hi] using [subst_measurement,subst_inst2,subst_budget,phi,subst_ap2]
  have row := Prf.impE h.allOpen.wk hj
  simp only [Syn.shift,subst_inst2] at row
  exact .andI row.andE₁ (.andI (radius_le_budget g u w v _ _ _ _ _ _ hi hj) row.andE₂)

#print axioms late
#print axioms phase_at
#print axioms value_fast
#print axioms value_at
#print axioms place
#print axioms observations
#print axioms radius_le_budget
#print axioms measurements_of_identities

end LeanProofs.IPRA.Analysis.GaussianNamedCyclotomicMeasure
