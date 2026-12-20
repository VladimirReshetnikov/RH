import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaHorizontalArc

/-! On an integral vertical row the two leading phases differ by the shifted horizontal coordinate. In the middle third the reduced difference is at most one sixth of a turn, in one of the two orientations. -/

set_option autoImplicit false
set_option maxHeartbeats 300000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaHorizontalAngles

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono)
open GaussianRationalLowerBounds (lower lower_congr product_lower)
open GaussianRationalMetric (bounded distanceBounded qsub)
open GaussianRationalHorner (qmul qadd qmul_canonical ofGaussian_represents)
open GaussianRationalReciprocal (bounded_product bound_congr)
open GaussianRationalDistanceOrder (distance_congr distance_triangle_same distance_radius_mono)
open GaussianRationalSyntheticDivision (qone qadd_sub_cancel)
open GaussianDominantPairAlgebra (radiusPoint)
open CharacterRootObservation (rootSample phaseInput)
open CharacterRootPhaseArithmetic (phaseInput_scale_order)
open CharacterRootUnitReserve (root_sample_unit_reserve)
open CharacterRootPhaseCutoffs (phasePrecisionFloor productBudget rootSample_product_nonwrapped_of_order)
open TerminalVacuumJacobiSigmaBandPhase (phase_bound)
open TerminalVacuumJacobiOriginFloor (phaseClock)
open CharacterRootObservation (subst_rootSample)
open CharacterRootPhaseArithmetic (rootSample_scale_order)
open GaussianRationalDistanceOrder (distance_symmetric)
open GaussianDominantPairAlgebra (radius_bounded)
open MetricTactics (bounded_sum_same)
open TerminalVacuumJacobiSigmaHorizontalQuarter (chord)
open GaussianRationalLowerWithError (lower_after_error)
open GaussianRationalLowerOrder (lower_mono)
open TerminalVacuumJacobiSigmaHorizontalSquare (square)
open TerminalVacuumJacobiSigmaHorizontalSum (arc phase)
open TerminalVacuumJacobiNormalizer (phaseFloor)
open LeanProofs.IPRA.DiophantineNumberTheory.SignedEuclidean (remainder remainder_range)
open TerminalVacuumSignedPhaseMod (same_residue)
open TerminalVacuumSignedPhaseAdd (budget phase_product)
open private reduced_natural from IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumSignedPhaseAdd
open LeanProofs.IPRA.DiophantineNumberTheory.SignedEuclidean (euclidean quotient)
open TerminalVacuumJacobiSigmaBandOrbit (band)
open TerminalVacuumJacobiSigmaCoordinates (halfAddress)
open TerminalVacuumJacobiSigmaHorizontalArc (root)
open TerminalVacuumJacobiSigmaDyadicRemainder (multiple)
open TerminalVacuumJacobiIndex (mode stepIndex)
open TerminalVacuumJacobiSummand (wave halfIndex phaseOrder phaseIndex order_positive)

variable {n : ℕ} {Γ : List (Fm PTm n)}

local notation "𝔞" t:max => Groth.ι (Q.mk Γ t)

def index (back : Bool) (B : PTm n) (a b : ZT n) :=
  phaseIndex (two*B) (halfAddress B a) b (mode back (two*B) b zero)

def aligned (P r : PTm n) (a b k : ZT n) :=
  le (num 6*r) P ⋏ ZT.eq (a+ZT.ofNat r-b) (ZT.ofNat P*k)

theorem difference (B : PTm n) (a b : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hb : Γ ⊢[PRAAx] remainder b (two*B) ≐ zero) :
    Γ ⊢[PRAAx] ZT.eq (index false B a b-index true B a b)
      (ZT.ofNat (num 16*(two*B))*halfAddress B a) := by
  have e := multiple (two*B) b (Common.one_le_mul _ _ Common.one_le_two hB) hb
  simp only [index,mode,stepIndex,Bool.false_eq_true,ite_false,ite_true]
  ipra_lc [phaseIndex,wave,halfIndex] 16*𝔞 B*ZT.toZ_eq e

theorem align (B : PTm n) (a b : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hb : Γ ⊢[PRAAx] remainder b (two*B) ≐ zero)
    (ha : Γ ⊢[PRAAx] band (two*B) a) :
    let N := two*B
    let r := remainder a N
    let k := quotient a N+ZT.ofNat one
    let x := index false B a b
    let y := index true B a b
    Γ ⊢[PRAAx] aligned (phaseOrder N) (num 16*N*monus B r) x y k ⋎
      aligned (phaseOrder N) (num 16*N*monus r B) y x (-k) := by
  intro N r k x y
  have he := (euclidean a N (Common.one_le_mul _ _ Common.one_le_two hB)).andE₁
  have d := difference B a b hB hb
  refine .orE (le_total r B) ?_ ?_
  · have e := eq_add_of_le (show le r B :: Γ ⊢[PRAAx] le r B from Prf.hyp0)
    have h : le r B :: Γ ⊢[PRAAx] le (num 3*monus B r) B := by
      ipra_le sl ha.andE₁.wk using rw [natEq e]; ipra_simps; ring
    refine .orI₁ (.andI ?_ ?_)
    · unfold phaseOrder N
      ipra_le 64*Groth.ι (Q.mk (le r B :: Γ) B)*sl h
    · ipra_lc [x,y,k,N,phaseOrder,halfAddress] ZT.toZ_eq d.wk+32*Groth.ι (Q.mk (le r B :: Γ) B)*(ZT.toZ_eq he.wk-natEq e)
  · have e := eq_add_of_le (show le B r :: Γ ⊢[PRAAx] le B r from Prf.hyp0)
    have h : le B r :: Γ ⊢[PRAAx] le (num 3*monus r B) B := by
      ipra_le sl ha.andE₂.wk using rw [natEq e]; ipra_simps; ring
    refine .orI₂ (.andI ?_ ?_)
    · unfold phaseOrder N
      ipra_le 64*Groth.ι (Q.mk (le B r :: Γ) B)*sl h
    · ipra_lc [x,y,k,N,phaseOrder,halfAddress] -ZT.toZ_eq d.wk-32*Groth.ι (Q.mk (le B r :: Γ) B)*(ZT.toZ_eq he.wk+natEq e)

#print axioms difference
#print axioms align

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaHorizontalAngles
