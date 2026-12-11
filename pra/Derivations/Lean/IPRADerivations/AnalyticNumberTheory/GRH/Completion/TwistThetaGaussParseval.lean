import IPRADerivations.Core.BinderTactics
import IPRADerivations.Core.OrderTactics
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.GaussianRationalSingleSlotSum
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaGaussPairEnergy

/-! Finite Parseval comparison for the original primitive quadratic twist,
with a dyadic error uniform over the actual character coefficients. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaGaussParseval

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalConjugation (point point_bound)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono_same)
open GaussianRationalFiniteSum (sum)
open GaussianRationalFlatMatrixSum (flatBody flatSum flat_body_at flat_eq_row_first)
open GaussianRationalFubini (row rowFirst)
open GaussianRationalHorner (qmul qzero subst_qmul qmul_canonical)
open GaussianRationalMetric (bounded distanceBounded subst_bounded)
open GaussianRationalNaturalScale (naturalPoint subst_naturalPoint)
open GaussianRationalReciprocal (bounded_product_one_left bound_congr)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRationalSingleSlotSum (slot slotSum slot_at slot_hit slot_miss sum_slot subst_slot)
open GaussianRationalSyntheticDivision (qmul_congr qmul_zero_right)
open MetricTactics (distance_zero_of_bounded)
open QSumTactics (qsum_distance_bounded)
open CharacterAdditiveGram (gram gram_diagonal gram_off_diagonal)
open CharacterCyclicRootMultiplication (cyclicProductBudget)
open CharacterRootConjugateComplement (innerProductBudget conjugateBudget)
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open CharacterRootSeparation (separationPrecision separationDenominator)
open ChangedLevelSampleProduct (sample_radius)
open GeneratedExponentTables (count)
open TwistThetaOriginalTruncation (character_unit)
open TwistThetaGaussPairEnergy (payload subst_payload energySum coefficientPair subst_coefficientPair
  coefficientAtPair subst_coefficientAtPair coefficient_at pairBody pair_at energy_as_gram_sum)
open TwistThetaResidueClasses (nativeTwist subst_nativeTwist)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def referenceBody : PTm 2 :=
  qmul (coefficientAtPair (var 1) (var 0) (var 0)) (naturalPoint (fstT (var 1)))

def diagonalMatrix : PTm 3 :=
  slot (var 1) (var 0) (inst2 referenceBody (var 0) (var 2))

def referenceEnergy (q o d c p : PTm n) : PTm n :=
  sum referenceBody (q*d) (pairT (q*d) (payload q o d c p))

theorem reference_at (q o d c p a : PTm n) :
    Γ ⊢[PRAAx] inst2 referenceBody a (pairT (q*d) (payload q o d c p)) ≐
      qmul (coefficientPair q o d c a a) (naturalPoint (q*d)) := by
  simp only [referenceBody, inst2, subst_qmul, subst_naturalPoint, subst_coefficientAtPair,
    subst_fstT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  apply qmul_congr (coefficient_at q o d c p a a)
  ipra_congr (naturalPoint (var 0) : PTm 1) with [fst_pair _ _]

theorem diagonal_at (i j x : PTm n) :
    inst3 diagonalMatrix i j x = slot j i (inst2 referenceBody i x) := by
  change Syn.subst ![i, j, x] (slot (var 1) (var 0) (inst2 referenceBody (var 0) (var 2))) = _
  simp only [subst_slot, subst_inst2, Syn.subst_var, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]

private theorem diagonal_row (H i x : PTm n) (hi : Γ ⊢[PRAAx] lt i H) :
    Γ ⊢[PRAAx] row diagonalMatrix i H x ≐ inst2 referenceBody i x := by
  refine (?_ : Γ ⊢[PRAAx] _ ≐ slotSum i H (inst2 referenceBody i x)).eqTrans ?_
  · ipra_qsum_congr [_live] using [GaussianRationalFubini.row, slotSum, shift_pairT, subst_inst2]
    let a := Syn.shift i
    let z := Syn.shift x
    rw [diagonal_at]
    exact (slot_at a (var 0) (inst2 referenceBody a z)).eqSymm
  · apply sum_slot _ _ _ _ hi
    simpa only [inst2, referenceBody, subst_qmul] using (qmul_canonical (Γ := Γ)
      (Syn.subst ![i, x] (coefficientAtPair (var 1) (var 0) (var 0)))
      (Syn.subst ![i, x] (naturalPoint (fstT (var 1)))))

private theorem diagonal_sum (H x : PTm n) (hH : Γ ⊢[PRAAx] le one H) :
    Γ ⊢[PRAAx] flatSum diagonalMatrix H H x ≐ sum referenceBody H x := by
  refine (flat_eq_row_first _ _ _ _ hH).eqTrans ?_
  ipra_qsum_congr [hi] using [rowFirst, shift_pairT]
  exact diagonal_row (Syn.shift H) (var 0) (Syn.shift x) hi

def gramBudget (H : PTm n) : PTm n :=
  H*innerProductBudget+H*cyclicProductBudget*separationDenominator H
ipra_subst gramBudget [innerProductBudget, conjugateBudget, cyclicProductBudget, separationDenominator,
  CharacterRootQuarterSeparation.halfTurnDenominator, CharacterRootQuarterFactors.separationFactor,
  CharacterRootComplement.complementProductBudget, CharacterRootWrappedProduct.wrapBudget,
  CharacterRootPhaseCutoffs.productBudget, pw, subst_ap2, PTm.subst_num]

private theorem subst_separation_precision {m : ℕ} (σ : Fin n → PTm m) (H : PTm n) :
    Syn.subst σ (separationPrecision H) = separationPrecision (Syn.subst σ H) := by
  simp only [separationPrecision, GaussianRootSchedule.subst_binaryLength, PTm.subst_mul, PTm.subst_add,
    CharacterRootQuarterSeparation.halfTurnDenominator, CharacterRootQuarterFactors.separationFactor,
    CharacterRootQuarterProduct.fourthPowerBudget, CharacterRootComplement.complementProductBudget,
    CharacterRootPhaseCutoffs.productBudget, two, one, PTm.subst_succ, PTm.subst_zero, pw, subst_ap2, PTm.subst_num]

def pairBudget (H C : PTm n) : PTm n := (C*C)*gramBudget H
ipra_subst pairBudget

def coefficientCap (q o d c C : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift q*Syn.shift d) ⟶
    bounded (nativeTwist (Syn.shift q) (Syn.shift o) (Syn.shift d) (Syn.shift c) (var 0)) (Syn.shift C) one)
ipra_subst coefficientCap [Syn.subst_shift, Syn.shift_subst]

private theorem cap_at (q o d c C a : PTm n) (h : Γ ⊢[PRAAx] coefficientCap q o d c C)
    (ha : Γ ⊢[PRAAx] lt a (q*d)) :
    Γ ⊢[PRAAx] bounded (nativeTwist q o d c a) C one := by
  ipra_elim h at a with [ha] using [coefficientCap, subst_bounded, subst_nativeTwist]

private theorem coefficient_pair_bound (q o d c C a b : PTm n)
    (ha : Γ ⊢[PRAAx] bounded (nativeTwist q o d c a) C one)
    (hb : Γ ⊢[PRAAx] bounded (nativeTwist q o d c b) C one) :
    Γ ⊢[PRAAx] bounded (coefficientPair q o d c a b) (C*C) one :=
  bounded_product_one_left (le_refl one) ha (point_bound _ _ _ (le_refl one) hb)

private theorem gram_target (p H a b s : PTm n)
    (hH : Γ ⊢[PRAAx] le one H) (ha : Γ ⊢[PRAAx] lt a H) (hb : Γ ⊢[PRAAx] lt b H)
    (hs : Γ ⊢[PRAAx] le (separationPrecision H) s) (hp : Γ ⊢[PRAAx] le (phasePrecisionFloor s) p) :
    Γ ⊢[PRAAx] distanceBounded (gram p H a b) (slot b a (naturalPoint H)) (gramBudget H) (unit s) := by
  refine .orE (eq_or_ne a b) ?_ ?_
  · ipra_branch heq with [hH, ha, hp]
    have same : (a ≐ b) :: Γ ⊢[PRAAx] gram p H a b ≐ gram p H a a := by
      ipra_congr (gram (var 0) (var 1) (var 2) (var 3) : PTm 4)
        with [.eqRefl p, .eqRefl H, .eqRefl a, heq.eqSymm]
        using [gram, GaussianRationalFiniteSum.subst_sum, CharacterAdditiveGram.subst_data]
    have h := distance_congr same.eqSymm (slot_hit b a _ heq.eqSymm).eqSymm (.eqRefl _) (.eqRefl _)
      (gram_diagonal p H a s hH ha hp)
    exact distance_radius_mono_same (unit_positive s) (le_add_right _ _) h
  · ipra_branch hne with [hH, ha, hb, hs, hp]
    have reverse : neg (a ≐ b) :: Γ ⊢[PRAAx] neg (b ≐ a) := .impI (.impE hne.wk Prf.hyp0.eqSymm)
    exact distance_congr (.eqRefl _) (slot_miss b a _ reverse).eqSymm (.eqRefl _) (.eqRefl _)
      (distance_zero_of_bounded (unit_positive s) (gram_off_diagonal p H a b s hH ha hb hne hs hp))

private theorem mask_product (q o d c H a b : PTm n) :
    let w := coefficientPair q o d c a b
    let u := coefficientPair q o d c a a
    Γ ⊢[PRAAx] qmul w (slot b a (naturalPoint H)) ≐ slot b a (qmul u (naturalPoint H)) := by
  intro w u
  refine .orE (eq_or_ne b a) ?_ ?_
  · ipra_branch heq
    have same : (b ≐ a) :: Γ ⊢[PRAAx] w ≐ u := by
      ipra_congr (coefficientPair (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) : PTm 6)
        with [.eqRefl q, .eqRefl o, .eqRefl d, .eqRefl c, .eqRefl a, heq]
    exact (qmul_congr same (slot_hit b a _ heq)).eqTrans (slot_hit b a _ heq).eqSymm
  · ipra_branch hne
    exact (qmul_congr (.eqRefl _) (slot_miss b a _ hne)).eqTrans
      ((qmul_zero_right w).eqTrans (slot_miss b a _ hne).eqSymm)

private theorem parseval_term (q o d c p C t s : PTm n)
    (hh : Γ ⊢[PRAAx] le one (q*d)) (ht : Γ ⊢[PRAAx] lt t (q*d*(q*d)))
    (hs : Γ ⊢[PRAAx] le (separationPrecision (q*d)) s) (hp : Γ ⊢[PRAAx] le (phasePrecisionFloor s) p)
    (hC : Γ ⊢[PRAAx] coefficientCap q o d c C) :
    let H := q*d
    let x := pairT H (payload q o d c p)
    Γ ⊢[PRAAx] distanceBounded (inst2 pairBody t x) (inst2 (flatBody diagonalMatrix) t (pairT H x))
      (pairBudget H C) (unit s) := by
  intro H x
  let a := quo t H
  let b := rem t H
  have hpos := Common.pos_of_one_le hh
  have ha : Γ ⊢[PRAAx] lt a H := Division.quo_lt_of_lt_mul hpos ht
  have hb : Γ ⊢[PRAAx] lt b H := (div_mod_at (x := t) hpos).andE₂
  have left := pair_at (Γ := Γ) q o d c p t
  have right := (flat_body_at (Γ := Γ) diagonalMatrix H t x).eqTrans (by
    rw [diagonal_at]
    ipra_congr (slot (var 0) (var 1) (var 2) : PTm 3)
      with [.eqRefl b, .eqRefl a, reference_at q o d c p a])
  have radius := distance_mul_left_one (unit_positive s)
    (coefficient_pair_bound q o d c C a b (cap_at q o d c C a hC ha) (cap_at q o d c C b hC hb))
    (gram_target p H a b s hh ha hb hs hp)
  exact distance_congr left.eqSymm ((mask_product q o d c H a b).eqTrans right.eqSymm)
    (.eqRefl _) (.eqRefl _) radius

/-- Finite Parseval at the original sampling clocks, for any uniform
bound `C` on the actual native character coefficients. -/
theorem finite_parseval_with_cap (q o d c p C s : PTm n)
    (hh : Γ ⊢[PRAAx] le one (q*d)) (hs : Γ ⊢[PRAAx] le (separationPrecision (q*d)) s)
    (hp : Γ ⊢[PRAAx] le (phasePrecisionFloor s) p) (hC : Γ ⊢[PRAAx] coefficientCap q o d c C) :
    let H := q*d
    Γ ⊢[PRAAx] distanceBounded (energySum q o d c p) (referenceEnergy q o d c p)
      ((H*H)*pairBudget H C) (unit s) := by
  intro H
  let x := pairT H (payload q o d c p)
  have sums := qsum_distance_bounded pairBody (flatBody diagonalMatrix) (H*H) x (pairT H x)
    (pairBudget H C) (unit s) (unit_positive s) (by
      ipra_enter [ht] with [hh, hs, hp, hC] using [H, x, subst_coefficientCap, subst_payload, Syn.shift, PTm.subst_mul, subst_pairT,
        subst_pairBudget, subst_gramBudget, subst_separation_precision, phasePrecisionFloor, unit, pw, subst_ap2]
      let sh (r : PTm n) := Syn.shift r
      exact parseval_term (sh q) (sh o) (sh d) (sh c) (sh p) (sh C) (var 0) (sh s)
        hh ht hs hp hC)
  exact distance_congr (energy_as_gram_sum q o d c p hh).eqSymm (diagonal_sum H x hh)
    (.eqRefl _) (.eqRefl _) sums

theorem native_coefficient_cap (q o d c : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (ho : Γ ⊢[PRAAx] lt o (count q)) :
    Γ ⊢[PRAAx] coefficientCap q o d c (pw (num 3) (num 8)) := by
  ipra_enter [_live] with [hq, ho] using [coefficientCap, subst_nativeTwist, subst_bounded,
    GeneratedExponentTables.subst_count, pw, subst_ap2, PTm.subst_num]
  let sh (r : PTm n) := Syn.shift r
  exact bound_congr (.eqRefl _) (one_mul _) (.eqRefl _)
    (bounded_product_one_left (le_refl one) (character_unit (sh d) (var 0))
      (sample_radius (sh q) (sh o) (sh c) (var 0) hq ho))

/-- The original retained primitive twist satisfies the explicit finite
Parseval comparison with its own coefficient radius. -/
theorem finite_parseval (q o d c p s : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hh : Γ ⊢[PRAAx] le one (q*d)) (hs : Γ ⊢[PRAAx] le (separationPrecision (q*d)) s)
    (hp : Γ ⊢[PRAAx] le (phasePrecisionFloor s) p) :
    let H := q*d
    Γ ⊢[PRAAx] distanceBounded (energySum q o d c p) (referenceEnergy q o d c p)
      ((H*H)*pairBudget H (pw (num 3) (num 8))) (unit s) :=
  finite_parseval_with_cap q o d c p _ s hh hs hp (native_coefficient_cap q o d c hq ho)

#print axioms finite_parseval

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaGaussParseval
