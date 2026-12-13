import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiHalfPeriodPhase
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiWindow
import IPRADerivations.Core.BinderTactics

/-! At the real half-period the original Gaussian weights of paired
modes agree. Their opposite phases cancel, uniformly in the Gaussian
precision and the length of the actual finite window. -/

set_option autoImplicit false
set_option maxHeartbeats 350000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiHalfPeriodWindow

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.DiophantineNumberTheory.SignedEuclidean (remainder)
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_congr zabs_neg)
open CharacterRootObservation (rootSample)
open GaussianCoefficientNameBounds (unit subst_unit unit_positive)
open GaussianDeterminantSignTransport (negative_involution)
open GaussianFourierMomentCommonGrid (weight subst_weight)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalHorner (qadd qmul qmul_canonical)
open GaussianRationalMatrixFiniteSums (negative_as_minusOne)
open GaussianRationalMetric (bounded qnegative qsub)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr qone)
open GaussianReciprocalHorner (qmul_associative)
open TerminalVacuumJacobiHalfPeriodPhase (clock rowCost phase_opposite wave_opposite opposite_turn)
open TerminalVacuumJacobiIndex (paired mode)
open TerminalVacuumJacobiLatticeRows (weight_bound)
open TerminalVacuumJacobiSummand (wave phaseIndex phaseOrder sample)
open TerminalVacuumJacobiWindow (body_at window subst_data)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "Z0" => ZT.ofNat zero
local notation "Z1" => ZT.ofNat one
local notation "O" => phaseOrder (two : PTm n)

namespace WindowSubst
ipra_subst clock [CharacterHalfTurnReadback.halfTurnClock,TerminalVacuumJacobiSummand.subst_phaseOrder,
  CharacterRootPhaseCutoffs.subst_phasePrecisionFloor,GaussianRootSchedule.subst_binaryLength,
  CharacterRootQuarterSeparation.halfTurnDenominator,CharacterRootQuarterSeparation.halfTurnPrecision,
  CharacterRootQuarterFactors.separationFactor,CharacterCyclicRootMultiplication.cyclicProductBudget,
  CharacterRootPhaseCutoffs.productBudget,CharacterRootWrappedProduct.wrapBudget,
  CharacterRootQuarterProduct.fourthPowerBudget,pw,two,one]
ipra_subst rowCost [TerminalVacuumSignedPhaseAdd.subst_budget,pw]
end WindowSubst

/-- Each pair is small at exactly the stored real half-period, with
no restriction on its mode and no comparison of Gaussian samples. -/
theorem row_bound (p q c d t j : PTm n) (hd : Γ ⊢[PRAAx] le one d)
    (hp : Γ ⊢[PRAAx] le (clock t) p) :
    Γ ⊢[PRAAx] bounded (paired p q two c d Z1 Z0 j) rowCost (unit t) := by
  let iPos := mode false two Z0 j
  let iNeg := mode true two Z0 j
  let W := weight q (zabs (wave two Z0 iPos)) (two*two) c d
  let W' := weight q (zabs (wave two Z0 iNeg)) (two*two) c d
  let a := phaseIndex two Z1 Z0 iPos
  let b := phaseIndex two Z1 Z0 iNeg
  let u := rootSample p O (remainder a O)
  let v := rootSample p O (remainder b O)
  have wa : Γ ⊢[PRAAx] W' ≐ W := by
    have abs := (zabs_congr (ZT.toZ_eq (wave_opposite (Γ := Γ) j))).eqTrans (zabs_neg _)
    unfold W' W
    ipra_congr (weight (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
      with [.eqRefl q,abs,.eqRefl _,.eqRefl c,.eqRefl d] using [subst_weight]
  have cancel := phase_opposite p t a b (ZT.ofNat j) hp (opposite_turn j)
  have ws := weight_bound q (zabs (wave two Z0 iPos)) (two*two) c d (by ipra_le!) hd
  have near := distance_mul_left_one (unit_positive t) ws cancel
  let m : PTm n := qnegative qone
  have negative_product : Γ ⊢[PRAAx] qmul W (qnegative v) ≐ qnegative (qmul W' v) :=
    ((qmul_congr (.eqRefl _) (negative_as_minusOne v)).eqTrans
      ((qmul_associative W m v).eqSymm.eqTrans
        ((qmul_congr ((qmul_commutative W m).eqTrans (qmul_congr (.eqRefl _) wa.eqSymm)) (.eqRefl _)).eqTrans
          ((qmul_associative m W' v).eqTrans (negative_as_minusOne (qmul W' v)).eqSymm))))
  have diff := distance_congr (.eqRefl _) negative_product (.eqRefl _) (.eqRefl _) near
  have equal : Γ ⊢[PRAAx] qsub (qmul W u) (qnegative (qmul W' v)) ≐ paired p q two c d Z1 Z0 j :=
    qadd_congr (.eqRefl _) (negative_involution _ (qmul_canonical _ _))
  exact bound_congr equal (.eqRefl _) (.eqRefl _) diff

/-- The original finite theta window tends to zero at the real
half-period with independently funded precision and window length. -/
theorem window_bound (p q c d t K : PTm n) (hd : Γ ⊢[PRAAx] le one d)
    (hp : Γ ⊢[PRAAx] le (clock t) p) :
    Γ ⊢[PRAAx] bounded (window p q two c d K Z1 Z0) (K*rowCost) (unit t) := by
  ipra_qsum_bound rowCost (unit t) [_hj] with [hd,hp] using
    [window,subst_data,subst_unit,WindowSubst.subst_clock,WindowSubst.subst_rowCost,
      ZT.subst_ofNat,PTm.subst_zero,PTm.subst_succ,two,one]
  ipra_scope j sh Δ
  exact bound_congr (body_at (sh p) (sh q) two (sh c) (sh d) j Z1 Z0).eqSymm
    (.eqRefl _) (.eqRefl _) (row_bound (sh p) (sh q) (sh c) (sh d) (sh t) j hd hp)

#print axioms row_bound
#print axioms window_bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiHalfPeriodWindow
