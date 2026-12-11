import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.RetainedCharacterInvolutionColumn
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.GaussianRationalFubini
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.QSumTactics
import IPRADerivations.Core.BinderTactics
import IPRADerivations.Core.LogicTactics

/-!
# Finite weighted sums over an involution residue class

This transposes the weighted character-column estimate so each character's
individual cutoff sum can be handled by its own Euler comparison. The weight
at the involution is constant along that character's sum.
-/

set_option autoImplicit false
set_option maxHeartbeats 950000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedInvolutionWeightedSum

open_ipra
open LeanProofs.IPRA.Analysis
open CharacterCyclicRootMultiplication (cyclicProductBudget)
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalFiniteSum (sum subst_sum)
open GaussianRationalFubini (column columnFirst row)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianReciprocalHorner (qmul_associative)
open GeneratedExponentTables (count subst_count)
open RetainedCharacterColumnCancellation (columnPrecision)
open RetainedCharacterColumnReindex (augmentedSample subst_augmentedSample)
open RetainedCharacterInvolutionColumn (classValue weightedBody weightedData weighted_body_at
  weighted_column_against_involution)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def parameters (q a p x : PTm n) : PTm n := pairT (pairT q p) (pairT a x)

ipra_subst parameters

private theorem subst_weightedData {m : ℕ} (σ : Fin n → PTm m) (q a t p : PTm n) :
    Syn.subst σ (weightedData q a t p) =
      weightedData (Syn.subst σ q) (Syn.subst σ a) (Syn.subst σ t) (Syn.subst σ p) := by
  simp only [weightedData, subst_pairT, RetainedCharacterColumnReindex.subst_data, PTm.subst_zero]

private theorem subst_classValue {m : ℕ} (σ : Fin n → PTm m) (q a t : PTm n) :
    Syn.subst σ (classValue q a t) = classValue (Syn.subst σ q) (Syn.subst σ a) (Syn.subst σ t) := by
  simp only [classValue, NonprincipalExponentCoefficient.subst_naturalPoint,
    PTm.subst_mul, PTm.subst_succ, subst_count, subst_eqb, rem, subst_ap2]

/-- One contribution at the positive integer `i+1` and the character ordinal `j`. -/
def matrix (w : PTm 2) : PTm 3 :=
  let z := var 2
  let q := fstT (fstT z)
  let p := sndT (fstT z)
  let a := fstT (sndT z)
  qmul (inst2 w (var 0) (sndT (sndT z)))
    (inst2 weightedBody (var 1) (weightedData q a (succ (var 0)) p))

theorem matrix_at (w : PTm 2) (q a p x i j : PTm n) :
    Γ ⊢[PRAAx] inst3 (matrix w) i j (parameters q a p x) ≐
      qmul (inst2 w i x) (inst2 weightedBody j (weightedData q a (succ i) p)) := by
  let z := parameters q a p x
  have first : Γ ⊢[PRAAx] fstT z ≐ pairT q p := fst_pair _ _
  have last : Γ ⊢[PRAAx] sndT z ≐ pairT a x := snd_pair _ _
  have fields : Γ ⊢[PRAAx] weightedData (fstT (fstT z)) (fstT (sndT z)) (succ i) (sndT (fstT z)) ≐
      weightedData q a (succ i) p := by
    ipra_congr (weightedData (var 0) (var 1) (var 2) (var 3) : PTm 4)
      with [first.fstE, last.fstE, .eqRefl _, first.sndE] using [subst_weightedData]
  simpa only [matrix, inst3, subst_qmul, subst_inst2, subst_weightedData, subst_fstT, subst_sndT,
    PTm.subst_succ, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, z] using
    qmul_congr (congrInst2 w (.eqRefl i) last.sndE) (congrInst2 weightedBody (.eqRefl j) fields)

def classBody (w : PTm 2) : PTm 2 :=
  let z := var 1
  qmul (inst2 w (var 0) (sndT (sndT z)))
    (classValue (fstT (fstT z)) (fstT (sndT z)) (succ (var 0)))

/-- The cutoff sum over the residue class, scaled by the number of characters. -/
def classSum (w : PTm 2) (q a X x : PTm n) : PTm n :=
  sum (classBody w) X (parameters q a zero x)

theorem class_body_at (w : PTm 2) (q a X i : PTm n) :
    Γ ⊢[PRAAx] inst2 (classBody w) i (parameters q a zero X) ≐
      qmul (inst2 w i X) (classValue q a (succ i)) := by
  let z := parameters q a zero X
  have first : Γ ⊢[PRAAx] fstT z ≐ pairT q zero := fst_pair _ _
  have last : Γ ⊢[PRAAx] sndT z ≐ pairT a X := snd_pair _ _
  have value : Γ ⊢[PRAAx] classValue (fstT (fstT z)) (fstT (sndT z)) (succ i) ≐
      classValue q a (succ i) := by
    ipra_congr (classValue (var 0) (var 1) (var 2) : PTm 3)
      with [first.fstE, last.fstE, .eqRefl _] using [subst_classValue]
  change Γ ⊢[PRAAx] Syn.subst ![i, z] (classBody w) ≐ _
  simpa only [classBody, subst_qmul, subst_inst2, subst_classValue, subst_fstT, subst_sndT,
    PTm.subst_succ, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one] using
    qmul_congr (congrInst2 w (.eqRefl i) last.sndE) value

private theorem row_at (w : PTm 2) (q a p x i : PTm n) :
    Γ ⊢[PRAAx] row (matrix w) i (succ (count q)) (parameters q a p x) ≐
      qmul (inst2 w i x) (sum weightedBody (succ (count q)) (weightedData q a (succ i) p)) := by
  ipra_qsum_congr using [subst_parameters, subst_weightedData, subst_inst2]
  exact matrix_at w _ _ _ _ _ _

/-- The actual cutoff summand for one character, before multiplication
by that character's value at the involution. -/
def eulerBody (w : PTm 2) : PTm 2 :=
  let z := sndT (var 1)
  let qp := fstT z
  qmul (augmentedSample (fstT qp) (sndT qp) (succ (var 0)) (fstT (var 1)))
    (inst2 w (var 0) (sndT (sndT z)))

theorem euler_body_at (w : PTm 2) (q a p x i j : PTm n) :
    Γ ⊢[PRAAx] inst2 (eulerBody w) i (pairT j (parameters q a p x)) ≐
      qmul (augmentedSample q p (succ i) j) (inst2 w i x) := by
  let z := parameters q a p x
  have tail := snd_pair (Γ := Γ) j z
  have qp := (congrFst tail).eqTrans (fst_pair _ _)
  have ax := (congrSnd tail).eqTrans (snd_pair _ _)
  have h : Γ ⊢[PRAAx] augmentedSample (fstT (fstT (sndT (pairT j z))))
      (sndT (fstT (sndT (pairT j z)))) (succ i) (fstT (pairT j z)) ≐ augmentedSample q p (succ i) j := by
    ipra_congr (augmentedSample (var 0) (var 1) (var 2) (var 3) : PTm 4)
      with [qp.fstE, qp.sndE, .eqRefl _, fst_pair _ _] using [subst_augmentedSample]
  simp only [eulerBody, inst2, subst_qmul, subst_augmentedSample, Syn.subst_subst,
    subst_vecCons, subst_vecEmpty, subst_fstT, subst_sndT, PTm.subst_succ, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  exact qmul_congr h (congrInst2 w (.eqRefl _) ax.sndE)

/-- The cutoff row for a character multiplied by its actual sample at
the fixed involution. -/
def signedEulerBody (w : PTm 2) : PTm 2 :=
  let z := sndT (var 1)
  let qp := fstT z
  qmul (augmentedSample (fstT qp) (sndT qp) (fstT (sndT z)) (var 0))
    (sum (eulerBody w) (fstT (var 1)) (pairT (var 0) z))

theorem signed_euler_body_at (w : PTm 2) (q a p X x j : PTm n) :
    Γ ⊢[PRAAx] inst2 (signedEulerBody w) j (pairT X (parameters q a p x)) ≐
      qmul (augmentedSample q p a j) (sum (eulerBody w) X (pairT j (parameters q a p x))) := by
  let z := parameters q a p x
  have tail := snd_pair (Γ := Γ) X z
  have qp := (congrFst tail).eqTrans (fst_pair _ _)
  have ax := (congrSnd tail).eqTrans (snd_pair _ _)
  simp only [signedEulerBody, inst2, subst_qmul, subst_augmentedSample, subst_sum,
    subst_pairT, subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  apply qmul_congr
  · ipra_congr (augmentedSample (var 0) (var 1) (var 2) (var 3) : PTm 4)
      with [qp.fstE, qp.sndE, ax.fstE, .eqRefl j] using [subst_augmentedSample]
  · exact GaussianRationalFiniteSum.sum_index_congr _ (fst_pair _ _) (congrPairT (.eqRefl _) tail)

private theorem character_at (w : PTm 2) (q a p X x j : PTm n) :
    Γ ⊢[PRAAx] column (matrix w) j X (parameters q a p x) ≐
      qmul (augmentedSample q p a j) (sum (eulerBody w) X (pairT j (parameters q a p x))) := by
  ipra_qsum_congr using [subst_parameters, subst_augmentedSample]
  let q' := Syn.shift q
  let a' := Syn.shift a
  let p' := Syn.shift p
  let x' := Syn.shift x
  let j' := Syn.shift j
  let i : PTm (n+1) := var 0
  exact ((matrix_at w q' a' p' x' i j').eqTrans
    (qmul_congr (.eqRefl _) (weighted_body_at q' a' (succ i) p' j'))).eqTrans
      ((qmul_commutative _ _).eqTrans ((qmul_associative _ _ _).eqTrans
        (qmul_congr (.eqRefl _) (euler_body_at w q' a' p' x' i j').eqSymm)))

/-- The transposed finite sum factors the constant involution weight out
of every exact individual character cutoff. -/
theorem character_first_eq (w : PTm 2) (q a p X x : PTm n) :
    Γ ⊢[PRAAx] columnFirst (matrix w) X (succ (count q)) (parameters q a p x) ≐
      sum (signedEulerBody w) (succ (count q)) (pairT X (parameters q a p x)) := by
  ipra_qsum_congr using [subst_parameters]
  exact (character_at w _ _ _ _ _ _).eqTrans (signed_euler_body_at w _ _ _ _ _ _).eqSymm

/-- The character-first reading is within the explicit finite error of the
weighted residue-class sum. The input weights may in particular be sampled
von Mangoldt weights. -/
theorem class_sum_through_characters (w : PTm 2) (q a p X x s B : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (ha : Γ ⊢[PRAAx] le one a) (haq : Γ ⊢[PRAAx] lt a q)
    (coprime : Γ ⊢[PRAAx] gcd a q ≐ one) (square : Γ ⊢[PRAAx] rem (a*a) q ≐ rem one q)
    (hp : Γ ⊢[PRAAx] le (phasePrecisionFloor (columnPrecision q s)) p)
    (caps : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift X) ⟶
      bounded (inst2 w (var 0) (Syn.shift x)) (Syn.shift B) one)) :
    Γ ⊢[PRAAx] distanceBounded (columnFirst (matrix w) X (succ (count q)) (parameters q a p x))
      (classSum w q a X x) (X*(B*(succ (count q)*cyclicProductBudget+one))) (unit s) := by
  ipra_qsum_fubini
  unfold classSum
  ipra_qsum_dist (B*(succ (count q)*cyclicProductBudget+one)) (unit s) [hi]
    with [hq, ha, haq, coprime, square, hp]
    using [subst_parameters, phasePrecisionFloor, LeanProofs.IPRA.AnalyticNumberTheory.SievePairSum.subst_gcd']
  have hcb : Syn.subst (fun j : Fin n => var j.succ) (cyclicProductBudget : PTm n) =
      cyclicProductBudget := by
    simp only [cyclicProductBudget, CharacterRootWrappedProduct.wrapBudget,
      CharacterRootPhaseCutoffs.productBudget, pw, subst_ap2, PTm.subst_add, PTm.subst_mul,
      PTm.subst_succ, PTm.subst_zero, PTm.subst_num]
  rw [hcb]
  have units : (fun i : Fin 2 => Syn.subst (fun j : Fin n => var j.succ) (![a, q] i)) =
      ![Syn.shift a, Syn.shift q] :=
    funext fun | 0 => rfl | 1 => rfl
  rw [units] at coprime
  exact distance_congr (row_at w _ _ _ _ _).eqSymm (class_body_at w _ _ _ _).eqSymm (.eqRefl _) (.eqRefl _)
    (distance_mul_left_one (unit_positive _) (caps.allOpen.wk.impE hi)
      (weighted_column_against_involution _ _ (succ (var 0)) _ _ hq ha haq
        (Common.one_le_succ _) coprime square hp))

#print axioms class_sum_through_characters
#print axioms character_first_eq

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedInvolutionWeightedSum
