import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiDisplacementName
import IPRADerivations.Analysis.Names.Arithmetic.GaussianNameReciprocal
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.GaussianRationalLowerOrder

/-! The actual signed displacement has a certified native reciprocal
at every nonzero step. The standard reciprocal-name construction reads
the original quotient denominator at its computed snapshot. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiReciprocalStepName

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianEuclideanDistanceName (pointCN)
open GaussianFastValueCut (exponent)
open GaussianNameArithmetic (multiplyF multiplyData recode_congr)
open GaussianNameEquivalence (crossEquivalent)
open GaussianNameReciprocal (apart anchor modulus reciprocal_congr)
open GaussianNameRingLaws (oneF)
open GaussianRationalHorner (canonical_unique)
open GaussianRationalLowerBounds (lower_congr)
open GaussianRationalLowerOrder (lower_mono)
open GaussianRationalReciprocal (reciprocal reciprocal_canonical)
open GaussianRootSchedule (binaryLength binary_length_correct)
open TerminalVacuumJacobiDisplacementName (snapshot snapshot_late)
open TerminalVacuumJacobiSignedGeometry (displacement displacement_lower size)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def separationBits (N : PTm n) := binaryLength (num 4*N)

def nameF : PR 2 := GaussianNameReciprocal.nameF TerminalVacuumJacobiDisplacementName.nameF

def nameData (d N : PTm n) (u v : ZT n) :=
  GaussianNameReciprocal.nameData (separationBits N) (TerminalVacuumJacobiDisplacementName.nameData d N u v)

def cmClock (N j : PTm n) (v : ZT n) :=
  let h := separationBits N
  snapshot (exponent (modulus h) j+anchor h) v

ipra_subst separationBits
ipra_subst nameData [TerminalVacuumJacobiDisplacementName.subst_nameData]
ipra_subst cmClock [TerminalVacuumJacobiDisplacementName.subst_snapshot]

/-- The literal positive lower norm bound certifies the generic native
reciprocal anchor, uniformly for all nonzero signed steps. -/
theorem apart_at (d N : PTm n) (u v : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (step : Γ ⊢[PRAAx] le one (size u v)) :
    Γ ⊢[PRAAx] apart TerminalVacuumJacobiDisplacementName.nameF (separationBits N)
      (TerminalVacuumJacobiDisplacementName.nameData d N u v) := by
  let h := separationBits N
  let r := snapshot (anchor h) v
  let X := displacement d r N u v
  let C := num 4*N
  have hc : Γ ⊢[PRAAx] le one C := Common.one_le_mul _ _ (by ipra_le!) hN
  have hu := unit_positive (Γ := Γ) h
  have budget := (binary_length_correct (Γ := Γ) C).andE₁
  have pay : Γ ⊢[PRAAx] le (one*C) (size u v*unit h) :=
    Common.mul_le_mul step budget
  have lower := lower_mono X (size u v) C one (unit h) hc hu pay (displacement_lower d r N u v hd hN)
  exact lower_congr (TerminalVacuumJacobiDisplacementName.name_at (anchor h) d N u v hN).eqSymm
    (.eqRefl _) (.eqRefl _) lower

theorem point_name (d N : PTm n) (u v : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (step : Γ ⊢[PRAAx] le one (size u v)) :
    Γ ⊢[PRAAx] pointCN nameF (nameData d N u v) :=
  GaussianNameReciprocal.name_fast _ _ _
    (TerminalVacuumJacobiDisplacementName.point_name d N u v hN) (apart_at d N u v hN hd step)

/-- A reciprocal name sample is exactly the original reciprocal at a
computed CM observation, with no extra recoding error. -/
theorem name_at (j d N : PTm n) (u v : ZT n) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] ap2 nameF j (nameData d N u v) ≐ reciprocal (displacement d (cmClock N j v) N u v) := by
  let h := separationBits N
  let r := exponent (modulus h) j+anchor h
  let X := TerminalVacuumJacobiDisplacementName.nameData d N u v
  let Y := reciprocal (displacement d (cmClock N j v) N u v)
  have raw := reciprocal_congr (TerminalVacuumJacobiDisplacementName.name_at r d N u v hN)
  have read := (GaussianNameReciprocal.name_at TerminalVacuumJacobiDisplacementName.nameF h X j).eqTrans
    (recode_congr raw)
  have canon : Γ ⊢[PRAAx] GaussianFastValueCut.recode Y ≐ Y :=
    canonical_unique _ _ _ _ (GaussianFastValueCut.recode_canonical Y) (reciprocal_canonical _)
      (GaussianRationalL1.raw_den_positive Y) (GaussianFastValueCut.recode_represents Y) (GaussianRationalL1.raw_represents Y)
  exact read.eqTrans canon

/-- The standard native product of the step and its original
reciprocal is the constant one name. -/
theorem inverse_product (d N : PTm n) (u v : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (step : Γ ⊢[PRAAx] le one (size u v)) :
    let f := TerminalVacuumJacobiDisplacementName.nameF
    let x := TerminalVacuumJacobiDisplacementName.nameData d N u v
    Γ ⊢[PRAAx] crossEquivalent (multiplyF f nameF) oneF (multiplyData f nameF x (nameData d N u v)) x :=
  GaussianNameReciprocal.product_one _ _ _
    (TerminalVacuumJacobiDisplacementName.point_name d N u v hN) (apart_at d N u v hN hd step)

theorem cmClock_late (N j : PTm n) (v : ZT n) : Γ ⊢[PRAAx] le j (cmClock N j v) := by
  let h := separationBits N
  let r := exponent (modulus h) j
  exact le_trans (le_add_right j _) (le_trans (le_add_right r _) (snapshot_late _ v))

#print axioms point_name
#print axioms name_at
#print axioms inverse_product

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiReciprocalStepName
