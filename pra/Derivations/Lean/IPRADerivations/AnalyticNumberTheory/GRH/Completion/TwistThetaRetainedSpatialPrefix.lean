import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaRetainedSpatialFold
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianFieldTactics

/-! The finite signed spatial sum agrees, with an explicit phase error, with
twice the literal positive theta sum of the selected primitive packet. -/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaRetainedSpatialPrefix

open_ipra
open LeanProofs.IPRA.Analysis
open CharacterHalfTurnReadback (halfTurnClock)
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open GaussianCoefficientNameBounds (unit unit_positive subst_unit)
open GaussianRationalBlockReflection (reflectedBody reflected_at reflected_blocks)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalFiniteSum (sum sum_succ sum_shift_first sum_canonical subst_sum)
open GaussianRationalFlatMatrixSum (flatBody flat_eq_row_first)
open GaussianRationalFubini (columnFirst rowFirst fubini)
open GaussianRationalHorner (qadd qmul qzero)
open GaussianInverseBinomialRows (pairAddBody)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr qmul_zero_left)
open GeneratedExponentTables (count subst_count)
open QSumTactics (qsum_compile_add qsum_read_add qsum_distance_bounded)
open RawExponentTableProgram (totientT subst_totientT)
open TwistThetaCandidateReadback (primeThetaBody)
open TwistThetaCharacterAmplitudes (characterData subst_characterData rawCharacterBody)
open TwistThetaNativeClassParity (reflectionBudget)
open TwistThetaNativeParitySign (parityBit)
open TwistThetaOriginalCoefficients (originalBody originalData subst_originalData)
open TwistThetaOriginalTruncation (thetaSum)
open TwistThetaResidueClasses (native_theta_row native_twist_period native_twist_zero)
open TwistThetaRetainedSpatialFold (args subst_args weighted subst_weighted weightedBody weighted_at matrix flat_cell_distance)
open TwistThetaSignedPeriodizedRows (reflectedIndex)

variable {n : ℕ} {Γ : List (Fm PTm n)}

ipra_subst halfTurnClock [CharacterRootPhaseCutoffs.subst_phasePrecisionFloor,
  CharacterRootQuarterSeparation.halfTurnPrecision, CharacterRootQuarterSeparation.halfTurnDenominator,
  CharacterRootQuarterFactors.separationFactor, CharacterRootQuarterProduct.fourthPowerBudget,
  CharacterCyclicRootMultiplication.cyclicProductBudget, CharacterRootWrappedProduct.wrapBudget,
  CharacterRootPhaseCutoffs.productBudget, GaussianRootSchedule.subst_binaryLength, pw, subst_ap2, PTm.subst_num]

ipra_subst reflectionBudget [CharacterCyclicRootMultiplication.cyclicProductBudget,
  CharacterRootWrappedProduct.wrapBudget, CharacterRootPhaseCutoffs.productBudget,
  TwistThetaGaussUnitEnergy.sampleRadius, pw, subst_ap2, PTm.subst_num]

private theorem multiple_zero (q o d c U V p z K : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hd : Γ ⊢[PRAAx] le two d) :
    Γ ⊢[PRAAx] weighted q o d c U V p z (q*d*K) ≐ qzero := by
  have hN : Γ ⊢[PRAAx] q*d*K ≐ q*d*K+zero := (add_zero _).eqSymm
  have read : Γ ⊢[PRAAx] weighted q o d c U V p z (q*d*K) ≐ weighted q o d c U V p z (q*d*K+zero) := by
    ipra_congr (weighted (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) (var 8) : PTm 9)
      with [.eqRefl q, .eqRefl o, .eqRefl d, .eqRefl c, .eqRefl U, .eqRefl V, .eqRefl p, .eqRefl z, hN]
      using [subst_weighted]
  have coef := native_twist_period q o d c K zero hq (Common.pos_of_two_le hd)
  exact read.eqTrans ((qmul_congr (coef.eqTrans (native_twist_zero q o d c hd)) (.eqRefl _)).eqTrans
    (qmul_zero_left _))

private theorem unshift (q o d c U V p z K : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hd : Γ ⊢[PRAAx] le two d) :
    let N := q*d*K
    let x := args q o d c U V p z
    Γ ⊢[PRAAx] sum (shiftBody weightedBody) N x ≐ sum weightedBody N x := by
  intro N x
  have tail := (weighted_at (Γ := Γ) q o d c U V p z N).eqTrans (multiple_zero q o d c U V p z K hq hd)
  have head : Γ ⊢[PRAAx] inst2 weightedBody zero x ≐ qzero := by
    refine (weighted_at (Γ := Γ) q o d c U V p z zero).eqTrans (?_ : Γ ⊢[PRAAx] _ ≐ _)
    refine (?_ : Γ ⊢[PRAAx] _ ≐ weighted q o d c U V p z (q*d*zero)).eqTrans
      (multiple_zero q o d c U V p z zero hq hd)
    ipra_congr (weighted (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) (var 8) : PTm 9)
      with [.eqRefl q, .eqRefl o, .eqRefl d, .eqRefl c, .eqRefl U, .eqRefl V, .eqRefl p, .eqRefl z,
        (mul_zero (q*d)).eqSymm] using [subst_weighted]
  have shift := (sum_shift_first (Γ := Γ) weightedBody N x).eqSymm.eqTrans (GaussianRationalFiniteSum.sum_succ weightedBody N x)
  ipra_gauss_eq with [shift, head, tail, sum_canonical (Γ := Γ) (shiftBody weightedBody) N x,
    sum_canonical (Γ := Γ) weightedBody N x]

private theorem shifted_theta (q o d c U V p z s N : PTm n) :
    Γ ⊢[PRAAx] sum (shiftBody weightedBody) N (args q o d c U V p z) ≐
      thetaSum rawCharacterBody N d U V (parityBit q o) p (characterData q o c s) z := by
  unfold thetaSum
  ipra_qsum_congr [_live] using [subst_args, subst_originalData, subst_characterData,
    TwistThetaRetainedSpatialFold.subst_parityBit, subst_pairT]
  ipra_scope i sh Δ
  exact (weighted_at (Γ := Δ) (sh q) (sh o) (sh d) (sh c) (sh U) (sh V) (sh p) (sh z) (succ i)).eqTrans
    (native_theta_row (sh q) (sh o) (sh d) (sh c) (sh s) i (sh U) (sh V)
      (parityBit (sh q) (sh o)) (sh p) (sh z)).eqSymm

def residueSum (q o d c U V p z K : PTm n) : PTm n :=
  columnFirst matrix K (q*d) (args q o d c U V p z)
ipra_subst residueSum [columnFirst, subst_sum, subst_pairT]

/-- Both half-lattices give the literal aligned positive theta prefix. -/
theorem residue_sum_double_theta (q o d c U V p z s K : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hd : Γ ⊢[PRAAx] Primes.prime d) (hr : Γ ⊢[PRAAx] rem d (num 8) ≐ num 7)
    (hc : Γ ⊢[PRAAx] le (phasePrecisionFloor s) c)
    (half : Γ ⊢[PRAAx] le (halfTurnClock (totientT q) s) c) (hV : Γ ⊢[PRAAx] le one V) :
    let N := q*d*K
    let T := thetaSum rawCharacterBody N d U V (parityBit q o) p (characterData q o c s) z
    Γ ⊢[PRAAx] distanceBounded (residueSum q o d c U V p z K) (qadd T T)
      (N*reflectionBudget) (unit s) := by
  intro N T
  let x := args q o d c U V p z
  let P := q*d
  let f := weightedBody
  let g := reflectedBody f
  let both := pairT x (pairT P x)
  have hP := Common.one_le_mul q d (Common.one_le_of_pos hq)
    (Common.one_le_of_pos (Common.pos_of_two_le hd.andE₁))
  have left : Γ ⊢[PRAAx] residueSum q o d c U V p z K ≐ sum (flatBody matrix) N (pairT P x) :=
    (GaussianRationalFubini.fubini (Γ := Γ) matrix K P x).eqSymm.eqTrans (flat_eq_row_first matrix K P x hP).eqSymm
  have pos := shifted_theta (Γ := Γ) q o d c U V p z s N
  have right : Γ ⊢[PRAAx] sum (pairAddBody f g) N both ≐ qadd T T := by
    have reflected := (reflected_blocks f P K x hP).eqTrans pos
    have forward := (unshift q o d c U V p z K hq hd.andE₁).eqSymm.eqTrans pos
    exact (qsum_compile_add f g N x (pairT P x) forward.eqSymm reflected.eqSymm).eqSymm
  refine distance_congr left.eqSymm right (.eqRefl _) (.eqRefl _) ?_
  refine qsum_distance_bounded _ _ _ _ _ _ _ (unit_positive s) ?_
  ipra_enter [_live] with [hq, ho, hd, hr, hc, half, hV] using
    [P, x, both, subst_args, subst_pairT, subst_unit, subst_reflectionBudget, subst_count,
      LeanProofs.IPRA.AnalyticNumberTheory.Fermat.subst_prime, rem, subst_ap2,
      CharacterRootPhaseCutoffs.subst_phasePrecisionFloor, subst_halfTurnClock, subst_totientT]
  ipra_scope t sh Δ
  let a := args (sh q) (sh o) (sh d) (sh c) (sh U) (sh V) (sh p) (sh z)
  let P' := sh q*sh d
  have near := flat_cell_distance (sh q) (sh o) (sh d) (sh c) (sh U) (sh V) (sh p) (sh z) (sh s) t
    hq ho hd hr hc half hV
  have positive := weighted_at (Γ := Δ) (sh q) (sh o) (sh d) (sh c) (sh U) (sh V) (sh p) (sh z) t
  have negative := (reflected_at (Γ := Δ) f P' t a).eqTrans
    (weighted_at (sh q) (sh o) (sh d) (sh c) (sh U) (sh V) (sh p) (sh z) (reflectedIndex P' t))
  exact distance_congr (.eqRefl _) (qsum_read_add f g t a (pairT P' a) positive negative).eqSymm
    (.eqRefl _) (.eqRefl _) near

#print axioms residue_sum_double_theta

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaRetainedSpatialPrefix
