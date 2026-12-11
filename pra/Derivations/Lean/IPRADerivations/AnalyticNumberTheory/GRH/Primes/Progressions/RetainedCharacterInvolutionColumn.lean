import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.RetainedCharacterProgressionColumn
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Totient.GcdFiber
import IPRADerivations.AnalyticNumberTheory.GRH.ChangedLevel.Reports.ChangedLevelSampleProduct
import IPRADerivations.Core.BinderTactics
import IPRADerivations.Core.OrderTactics
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianFieldTactics
import IPRADerivations.Core.LogicTactics

/-!
# Reading character orthogonality in a residue class of order two

Multiplication by a residue with square one sends its own class to the
identity class. The generated character column at the translated input
therefore supplies the original pointwise approximation in that class.
The ordinary RH reduction uses the class `9239` modulo `18480`.
-/

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedCharacterInvolutionColumn

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.GcdFiber (eqb_iff)
open LeanProofs.IPRA.AnalyticNumberTheory.Multiplicative (gcd_rem)
open ChangedLevelSampleProduct (sample_product)
open ChangedLevelUnitProducts (unit_rem_product)
open CharacterCyclicRootMultiplication (cyclicProductBudget)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalFiniteSum (sum)
open RetainedCharacterColumnReindex (augmentedSample subst_augmentedSample augmented_sample_retained
  augmented_sample_principal sampleBody sample_body_at augmented_sum)
open GeneratedExponentTables (subst_count)
open GaussianRationalMetric (distanceBounded)
open GeneratedExponentTables (count)
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open RetainedCharacterColumn (characterColumn)
open RetainedCharacterColumnCancellation (columnPrecision)
open RetainedCharacterProgressionColumn (column_against_progression progressionValue residueBit
  residue_iff_identity)
open StandardGaussianFiniteFolds (naturalPoint)
open NonprincipalExponentCoefficient (subst_naturalPoint)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The characteristic function of the involution class is the identity
test after multiplication by its least positive representative. -/
theorem residue_bit_at_involution (q a t : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (ha : Γ ⊢[PRAAx] le one a)
    (haq : Γ ⊢[PRAAx] lt a q) (ht : Γ ⊢[PRAAx] le one t)
    (square : Γ ⊢[PRAAx] rem (a*a) q ≐ rem one q) :
    Γ ⊢[PRAAx] residueBit (a*t) q ≐ eqb (rem t q) a := by
  have pos := Common.pos_of_two_le hq
  have repr := (Division.div_mod_of_lt pos haq).andE₂
  have moved : Γ ⊢[PRAAx] rem (a*rem (a*t) q) q ≐ rem t q := by
    ipra_rw [Euler.rem_mul_rem hq a (a*t), ← mul_assoc a a t,
      LeanProofs.IPRA.Foundations.ChineseRemainder.rem_mul_congr_both pos square (.eqRefl (rem t q)), one_mul t]
  have identity : Γ ⊢[PRAAx] rem (a*rem one q) q ≐ a :=
    (Euler.rem_mul_rem hq a one).eqTrans (by ipra_rw [Common.mul_one_right a, repr])
  have read := residue_iff_identity (a*t) q (by ipra_pos [ha, ht]) (le_of_lt hq)
  refine eqb_iff (.impI ?_) (.impI ?_)
  · ipra_rw [← moved.wk, Prf.iffMp read.wk Prf.hyp0, identity.wk]
  · have h0 : (rem t q ≐ a) :: Γ ⊢[PRAAx] rem t q ≐ a := .hyp0
    exact Prf.iffMpr read.wk (by ipra_rw [← Euler.rem_mul_rem hq.wk a t, h0, square.wk])

/-- The scaled indicator of the prescribed residue class. -/
def classValue (q a t : PTm n) : PTm n := naturalPoint (succ (count q)*eqb (rem t q) a)

/-- The shifted column of generated characters approximates the scaled
indicator of the involution class through the existing identity-class bound. -/
theorem column_against_involution (q a t p s : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (ha : Γ ⊢[PRAAx] le one a)
    (haq : Γ ⊢[PRAAx] lt a q) (ht : Γ ⊢[PRAAx] le one t)
    (square : Γ ⊢[PRAAx] rem (a*a) q ≐ rem one q)
    (hp : Γ ⊢[PRAAx] le (phasePrecisionFloor (columnPrecision q s)) p) :
    Γ ⊢[PRAAx] distanceBounded (characterColumn q p (a*t)) (classValue q a t) one (pw two s) := by
  have value : Γ ⊢[PRAAx] progressionValue q (a*t) ≐ classValue q a t := by
    unfold progressionValue classValue
    ipra_rw [residue_bit_at_involution q a t hq ha haq ht square] using [subst_naturalPoint]
  ipra_dist_congr (column_against_progression q p (a*t) s (le_of_lt hq) (by ipra_pos [ha, ht]) hp)
    with [value]

private theorem principal_translation (q a t p : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (ha : Γ ⊢[PRAAx] gcd a q ≐ one) :
    Γ ⊢[PRAAx] qmul (augmentedSample q p a (count q)) (augmentedSample q p t (count q)) ≐
      augmentedSample q p (a*t) (count q) := by
  have unit := unit_rem_product a t hq
  have e := gcd_rem hq (a*t)
  have bit : Γ ⊢[PRAAx] eqb (gcd t q) one ≐ eqb (gcd (a*t) q) one :=
    eqb_iff (.impI (e.wk.eqSymm.eqTrans (.impE unit.andE₂.wk (.andI ha.wk Prf.hyp0))))
      (.impI (Prf.impE unit.andE₁.wk (e.wk.eqTrans Prf.hyp0)).andE₂)
  ipra_rw [augmented_sample_principal q p a, augmented_sample_principal q p t,
    augmented_sample_principal q p (a*t), eqb_of_eq ha, bit] using [subst_naturalPoint]
  ipra_gauss_eq using [naturalPoint]

/-- The two sampled factors approximate the character evaluated at the
product, including the principal row. -/
theorem augmented_sample_product (q a t p s o : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (ha : Γ ⊢[PRAAx] gcd a q ≐ one)
    (ho : Γ ⊢[PRAAx] lt o (succ (count q))) (hp : Γ ⊢[PRAAx] le (phasePrecisionFloor s) p) :
    Γ ⊢[PRAAx] distanceBounded
      (qmul (augmentedSample q p a o) (augmentedSample q p t o))
      (augmentedSample q p (a*t) o) cyclicProductBudget (unit s) := by
  ipra_rcases Order.lt_succ_cases ho as retained | principal with [hq, ha, hp]
  · ipra_dist_congr (sample_product q o p a t s hq retained ha hp)
      with [augmented_sample_retained q p a o retained, augmented_sample_retained q p t o retained,
        augmented_sample_retained q p (a*t) o retained]
  · have eq : (o ≐ count q) :: Γ ⊢[PRAAx]
        qmul (augmentedSample q p a o) (augmentedSample q p t o) ≐ augmentedSample q p (a*t) o := by
      ipra_rw [principal] using [subst_augmentedSample]
      exact principal_translation q a t p hq ha
    ipra_metric_chain [] with [eq]

/-- Pack the parameters for the two character samples in one row. -/
def weightedData (q a t p : PTm n) : PTm n :=
  pairT (RetainedCharacterColumnReindex.data q p a zero)
    (RetainedCharacterColumnReindex.data q p t zero)

def weightedBody : PTm 2 :=
  qmul (inst2 sampleBody (var 0) (fstT (var 1))) (inst2 sampleBody (var 0) (sndT (var 1)))

theorem weighted_body_at (q a t p o : PTm n) :
    Γ ⊢[PRAAx] inst2 weightedBody o (weightedData q a t p) ≐
      qmul (augmentedSample q p a o) (augmentedSample q p t o) := by
  simp only [weightedBody, inst2, subst_qmul, Syn.subst_subst, subst_vecCons, subst_vecEmpty,
    subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  change Γ ⊢[PRAAx] qmul (inst2 sampleBody o (fstT (weightedData q a t p)))
    (inst2 sampleBody o (sndT (weightedData q a t p))) ≐ _
  dsimp only [weightedData]
  ipra_rw [fst_pair _ _, snd_pair _ _, sample_body_at q p a zero o, sample_body_at q p t zero o]

/-- A weighted character column for an involution class. Each ordinal is
weighted by its sample at the representative, which represents its own
inverse there. -/
theorem weighted_column_against_involution (q a t p s : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (ha : Γ ⊢[PRAAx] le one a)
    (haq : Γ ⊢[PRAAx] lt a q) (ht : Γ ⊢[PRAAx] le one t)
    (unitA : Γ ⊢[PRAAx] gcd a q ≐ one)
    (square : Γ ⊢[PRAAx] rem (a*a) q ≐ rem one q)
    (hp : Γ ⊢[PRAAx] le (phasePrecisionFloor (columnPrecision q s)) p) :
    Γ ⊢[PRAAx] distanceBounded (sum weightedBody (succ (count q)) (weightedData q a t p))
      (classValue q a t) (succ (count q)*cyclicProductBudget+one) (unit s) := by
  let N := succ (count q)
  let x := weightedData q a t p
  let y := RetainedCharacterColumnReindex.data q p (a*t) zero
  have hq' := Common.pos_of_two_le hq
  have stage : Γ ⊢[PRAAx] le (phasePrecisionFloor s) p :=
    le_trans (add_le_add_right (num 526) (le_add_left s _)) hp
  have observation := GaussianRationalRiemannRefinement.sum_distance weightedBody sampleBody
    N x y cyclicProductBudget (unit s) (unit_positive s) (by
      unfold GaussianRationalRiemannRefinement.termsDistance
      ipra_enter [ho] with [hq', unitA, stage] using [N, x, y, weightedData,
        RetainedCharacterColumnReindex.subst_data, subst_count, phasePrecisionFloor,
        LeanProofs.IPRA.AnalyticNumberTheory.SievePairSum.subst_gcd',
        cyclicProductBudget, CharacterRootWrappedProduct.wrapBudget, CharacterRootPhaseCutoffs.productBudget]
      have fields : (fun i : Fin 2 => Syn.subst (fun j : Fin n => var j.succ) (![a, q] i)) =
          ![Syn.shift a, Syn.shift q] := by
        funext i
        fin_cases i <;> rfl
      rw [fields] at unitA
      ipra_dist_congr
        (augmented_sample_product _ _ (Syn.shift t) _ _ (var 0) hq' unitA ho stage)
        with [weighted_body_at (Syn.shift q) (Syn.shift a) (Syn.shift t) (Syn.shift p) (var 0),
          sample_body_at (Syn.shift q) (Syn.shift p) (Syn.shift a * Syn.shift t) zero (var 0)]
        using [weightedData, cyclicProductBudget, CharacterRootWrappedProduct.wrapBudget,
          CharacterRootPhaseCutoffs.productBudget])
  ipra_metric_chain [observation, augmented_sum q p (a*t) zero,
    column_against_involution q a t p s hq ha haq ht square hp] using [N, x, y, unit]

/-- The ordinary RH twist class is a unit of order two in its conductor. -/
theorem ordinary_twist_class :
    Γ ⊢[PRAAx] (gcd (num 9239) (num 18480) ≐ one) ⋏
      (rem (num 9239*num 9239) (num 18480) ≐ rem one (num 18480)) := by
  let q : PTm n := num 18480
  let a : PTm n := num 9239
  have hq : Γ ⊢[PRAAx] le two q := by dsimp only [q]; ipra_le!
  have hq' := Common.pos_of_two_le hq
  have h1 := hq
  change Γ ⊢[PRAAx] lt one q at h1
  have remainderOne := (Division.div_mod_of_lt hq' h1).andE₂
  have remainderSquare : Γ ⊢[PRAAx] rem (a*a) q ≐ one :=
    (LeanProofs.IPRA.div_mod_unique_at (q := num 4619) hq' (by dsimp only [a, q]; ipra_ring) h1).andE₂
  have coprimeOne := LeanProofs.IPRA.AnalyticNumberTheory.PowerResidue.gcd_one_left (Γ := Γ) q
  have coprimeSquare :=
    (LeanProofs.IPRA.DiophantineNumberTheory.QuarticStep.congrGcd remainderSquare (.eqRefl q)).eqTrans coprimeOne
  exact .andI (Prf.impE (unit_rem_product a a hq').andE₁ coprimeSquare).andE₁
    (remainderSquare.eqTrans remainderOne.eqSymm)

#print axioms ordinary_twist_class
#print axioms residue_bit_at_involution
#print axioms column_against_involution
#print axioms augmented_sample_product
#print axioms weighted_column_against_involution

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedCharacterInvolutionColumn
