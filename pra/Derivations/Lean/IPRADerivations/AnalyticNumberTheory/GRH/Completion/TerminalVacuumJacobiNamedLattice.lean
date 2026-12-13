import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiPhaseName
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiCanonicalPhase
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.MellinCostSchedule

/-! Put the checked degree-one canonical lattice multiplier itself
on a native name and synchronize it with the actual theta observations. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiNamedLattice

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.DiophantineNumberTheory.SignedEuclidean (remainder remainder_range subst_remainder)
open CharacterRootPhaseCutoffs (productBudget phasePrecisionFloor)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianEuclideanDistanceName (pointCN)
open GaussianNameArithmetic (multiplyF multiplyData multiplyModulus multiply_fast)
open GaussianNameBounds (U sample_bound)
open GaussianNameEquivalence (crossEquivalent)
open GaussianNameRingLaws (multiply_sample_error equivalent_of_envelope)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric distance_triangle_same)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianValueNormalizerExtensionality (rawDiagonal)
open TerminalVacuumJacobiCanonicalPhase (canonicalIndex canonicalMultiplier name_lattice_shift)
open TerminalVacuumJacobiCofinal (head)
open TerminalVacuumJacobiLatticeLaw (displace subst_displace)
open TerminalVacuumJacobiNormalizedCofinal (cost cost_positive)
open TerminalVacuumJacobiPointName (nameF data point_name)
open TerminalVacuumJacobiScheduled (phase coefficient)
open TerminalVacuumJacobiSummand (phaseOrder order_positive)

variable {n : ℕ} {Γ : List (Fm PTm n)}

abbrev phaseF : PR 2 := TerminalVacuumJacobiPhaseName.nameF

def phaseData (N d : PTm n) (a b u v : ZT n) :=
  TerminalVacuumJacobiPhaseName.data (phaseOrder N) (remainder (canonicalIndex d N a b u v) (phaseOrder N))

open TerminalVacuumJacobiCanonicalPhase (canonicalCharacteristic conjugateFirst conjugateSecond)
open TerminalVacuumFourierPeriodRows (basisConstant)
open TerminalVacuumPeriodPhase (pairing)

ipra_subst basisConstant [quo]
ipra_subst pairing [ZT.subst_mul,ZT.subst_sub]
ipra_subst conjugateFirst [ZT.subst_add,ZT.subst_mul,ZT.subst_ofNat]
ipra_subst conjugateSecond [ZT.subst_neg]
ipra_subst canonicalCharacteristic
ipra_subst canonicalIndex [ZT.subst_mul,ZT.subst_sub,ZT.subst_ofNat]
ipra_subst phaseData [subst_remainder]

private theorem scheduled_phase (N d j : PTm n) :
    Γ ⊢[PRAAx] le (phasePrecisionFloor j) (phase N d (unit j)) := by
  let E := cost d*unit j
  let K := head E
  let B : PTm n := TerminalVacuumJacobiObservationRate.rowBudget
  let C := TerminalVacuumJacobiSnapshotWindow.rowBudget N K d
  have Epos : Γ ⊢[PRAAx] le (unit j) E :=
    le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right _ (cost_positive d))
  have cap : Γ ⊢[PRAAx] le (two*pw (num 3) (num 8)) B := by
    unfold B TerminalVacuumJacobiObservationRate.rowBudget TerminalVacuumJacobiObservationRate.sampleBudget
    ipra_le!
  have p := GaussianFactorBudget.power_positive (Γ := Γ) (num 3) (num 8) (by ipra_le!)
  have Bpos := le_trans (Common.one_le_mul _ _ Common.one_le_two p) cap
  have Kpos : Γ ⊢[PRAAx] le one K := Common.one_le_succ _
  have Ppos : Γ ⊢[PRAAx] le one (K*B+K*C) :=
    le_trans (Common.one_le_mul _ _ Kpos Bpos) (le_add_right _ _)
  have Upos : Γ ⊢[PRAAx] le E ((K*B+K*C)*E) :=
    le_congr (one_mul E) (.eqRefl _) (mul_le_mul_right E Ppos)
  have late := MellinCostSchedule.le_binary_length j ((K*B+K*C)*E) (le_trans Epos Upos)
  have exp : Γ ⊢[PRAAx] le j (coefficient N d (unit j)) := le_trans late (le_add_right _ _)
  exact le_trans (add_le_add_right _ exp) (le_trans (le_add_right _ _) (le_add_right _ _))

theorem multiplier_name (N d : PTm n) (a b u v : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) : Γ ⊢[PRAAx] pointCN phaseF (phaseData N d a b u v) := by
  have hP := order_positive N hN
  exact TerminalVacuumJacobiPhaseName.point_name _ _ hP (le_of_lt (remainder_range _ _ hP))

private def budget (N d : PTm n) (a b u v : ZT n) :=
  multiplyModulus phaseF nameF (phaseData N d a b u v) (data N d a b)+one+
    U nameF (data N d a b)*productBudget+one

ipra_subst budget [productBudget]

private theorem diagonal (N d j : PTm n) (a b u v : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    Γ ⊢[PRAAx] distanceBounded
      (ap2 (multiplyF phaseF nameF) j (multiplyData phaseF nameF (phaseData N d a b u v) (data N d a b)))
      (ap2 nameF j (data N d (displace N a u) (displace N b v)))
      (budget N d a b u v) (unit j) := by
  let x := phaseData N d a b u v
  let y := data N d a b
  let z := ap2 nameF j y
  let p := phase N d (unit j)
  let χ := canonicalMultiplier d p N a b u v
  have hE := unit_positive (Γ := Γ) j
  have hJ := point_name N d a b hN hd
  have hχ := multiplier_name N d a b u v hN
  have hP := order_positive N hN
  have late := TerminalVacuumJacobiPhaseName.against_name p (phaseOrder N)
    (remainder (canonicalIndex d N a b u v) (phaseOrder N)) j j hP
    (le_of_lt (remainder_range _ _ hP)) (scheduled_phase N d j) (le_refl j)
  have err := distance_mul_left_one hE (sample_bound nameF y j hJ) (distance_symmetric _ _ _ _ hE late)
  have rot := distance_congr (qmul_commutative _ _) (qmul_commutative z χ) (.eqRefl _) (.eqRefl _) err
  have start := multiply_sample_error phaseF nameF x y j hχ hJ
  have finish := distance_symmetric _ _ _ _ hE (name_lattice_shift j d N a b u v hN hd)
  exact distance_triangle_same _ _ _ _ _ (unit j) hE
    (distance_triangle_same _ _ _ _ _ (unit j) hE start rot) finish

/-- The actual normalized twisted theta value transforms by the
canonical principal-CM multiplier as an equality of names. -/
theorem lattice_shift (N d : PTm n) (a b u v : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    Γ ⊢[PRAAx] crossEquivalent (multiplyF phaseF nameF) nameF
      (multiplyData phaseF nameF (phaseData N d a b u v) (data N d a b))
      (data N d (displace N a u) (displace N b v)) := by
  refine equivalent_of_envelope _ _ _ _ (budget N d a b u v)
    (multiply_fast _ _ _ _ (multiplier_name N d a b u v hN) (point_name N d a b hN hd))
    (point_name N d _ _ hN hd) ?_
  unfold rawDiagonal
  ipra_enter with [hN,hd] using [subst_budget,subst_phaseData,TerminalVacuumJacobiPointName.subst_data,subst_displace]
  ipra_scope j sh Δ
  let w := fun (z : ZT n) => z.subst (fun i => var i.succ)
  exact diagonal (sh N) (sh d) j (w a) (w b) (w u) (w v) hN hd

#print axioms multiplier_name
#print axioms lattice_shift

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiNamedLattice
