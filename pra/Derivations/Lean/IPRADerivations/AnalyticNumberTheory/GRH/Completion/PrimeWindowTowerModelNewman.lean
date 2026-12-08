import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PrimeWindowTowerModelQuotient
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PrimeWindowTowerModelTableSum
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PrimeWindowTowerModelCombine

/-!
# A polynomial model of the function of Newman's method on a disk about the pole

`PrimeWindowTowerNewmanFunction.newmanFunction M e J k k' z` is
`x·Σ_o (-V_o'/V_o)(z) + (1 - x·G'(z)/G(z))` with `x = z - c`, where `c` is the pole, the `V_o`
are the scheduled tables of the nonprincipal ordinals `o < count (M^e)` and `G` is the principal
source. The model replaces every quotient by the polynomial table of
`PrimeWindowTowerModelQuotient`:

    newmanModel M e J k k' K = 1 + (X - c)·(Σ_o characterTable (M^e) o J k K + principalTable M J k' K)

is one coefficient table.

* `character_sum_table_error`: the table `characterSumTable q J k K` of the sum over the ordinals
  is within `count q·derivativeCap(q)·2·N/2^(K+1)` of `characterSum q J k z`.
* `newman_model_evaluation`: the value of the model.
* `newman_model_at_pole`: the model has the value `1` at the pole.
* `newman_model_error`: for every canonical `z` with `|z - c| ≤ 1/R`, where
  `R ≥ scheduledRadius (M^e) N + principalRadius M J`,

      |newmanFunction M e J k (reportStage M J u) z - evaluate (newmanModel …) z|
        ≤ (count q·derivativeCap(q)·2·N + derivativeCap M J·16·M) / 2^(K+1),   q = M^e.

The hypotheses are `2 ≤ M`, `4 ∣ M`, `2 ≤ e`, `M^e ≤ N^A`, `guardThreshold M A ≤ N`, and the
stage floors `uniformStage M e J 1 ≤ k`, `clock 0 ≤ k`. The numerator of the error does not
depend on the stages or on the cap `K`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowTowerModelNewman

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GeneratedExponentTables (count)
open GaussianCoefficientNameBounds (bounded_radius_mono_den unit unit_positive)
open GaussianCoefficientNormOrder (qsub_self)
open GaussianInverseBinomialRows (negative_product)
open GaussianRationalCoefficientScaling (qmul_add)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalFiberRightInverse (multiply_negative_right)
open GaussianRationalHorner (canonical evaluate positive_product qadd qmul)
open GaussianRationalMetric (bounded distanceBounded qnegative qsub)
open GaussianRationalPowerDifference (distance_refl_zero)
open GaussianRationalQuotientPerturbation (quotient)
open GaussianRationalReciprocal (qone reciprocal)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRationalSumAlgebra (qadd_associative)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr qmul_zero_left qone_canonical)
open GaussianRationalTranslation (evaluate_congr)
open GaussianReciprocalHorner (qadd_commutative qadd_zero_right)
open PrimeRemainderPrincipalLogDerivative (reportStage)
open PrimeRemainderPrincipalRealLogDerivative (poleDenominator)
open PrimeWindowTowerCharactersPointwise (counterexample)
open PrimeWindowTowerCharactersSum (characterSum quotientBody quotientData quotient_body_at)
open PrimeWindowTowerGuard (guardThreshold)
open PrimeWindowTowerGuardStage (guard_stage_le_uniform uniformStage)
open PrimeWindowTowerModelCombine (joined joined_evaluation poleFactor pole_factor_evaluation)
open PrimeWindowTowerModelDefect (principalRadius scheduledRadius)
open PrimeWindowTowerModelQuotient
open PrimeWindowTowerModelTableSum (tableSum table_sum_distance valueBody)
open PrimeWindowTowerNewmanFunction (newmanFunction)
open PrincipalTaylorSplit (source)
open QuadraticRightBoxGrid (centeredVertex)
open RetainedTaylorEvaluationName (clock)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## The family of the nonprincipal tables -/

/-- The packed parameters of the family. -/
def familyData (q J k K : PTm n) : PTm n := pairT (pairT q J) (pairT k K)

/-- The table of the ordinal `var 0` with the parameters packed in `var 1`. -/
def familyTerm : PTm 2 :=
  characterTable (fstT (fstT (var 1))) (var 0) (sndT (fstT (var 1))) (fstT (sndT (var 1)))
    (sndT (sndT (var 1)))

def familyF : PR 2 := PTm.toPR familyTerm

theorem family_raw (o y : PTm n) :
    Γ ⊢[PRAAx] ap2 familyF o y ≐
      characterTable (fstT (fstT y)) o (sndT (fstT y)) (fstT (sndT y)) (sndT (sndT y)) := by
  have read : Syn.subst ![o,y] familyTerm =
      characterTable (fstT (fstT y)) o (sndT (fstT y)) (fstT (sndT y)) (sndT (sndT y)) := by
    simp only [familyTerm,subst_characterTable,subst_fstT,subst_sndT,Syn.subst_var,
      Matrix.cons_val_zero,Matrix.cons_val_one]
  have e := toPR_eq (Γ := Γ) familyTerm ![o,y]
  rw [read] at e
  exact e

theorem family_length (o y : PTm n) :
    Γ ⊢[PRAAx] length (ap2 familyF o y) ≐ length (ap2 familyF zero y) :=
  (congrFst (family_raw o y)).eqTrans
    ((character_table_length _ _ _ _ _).eqTrans
      ((congrFst (family_raw zero y)).eqTrans (character_table_length _ _ _ _ _)).eqSymm)

theorem family_at (o q J k K : PTm n) :
    Γ ⊢[PRAAx] ap2 familyF o (familyData q J k K) ≐ characterTable q o J k K := by
  let y := familyData q J k K
  have r₁ : Γ ⊢[PRAAx] fstT y ≐ pairT q J := fst_pair _ _
  have r₂ : Γ ⊢[PRAAx] sndT y ≐ pairT k K := snd_pair _ _
  have e₁ : Γ ⊢[PRAAx] fstT (fstT y) ≐ q := (congrFst r₁).eqTrans (fst_pair _ _)
  have e₂ : Γ ⊢[PRAAx] sndT (fstT y) ≐ J := (congrSnd r₁).eqTrans (snd_pair _ _)
  have e₃ : Γ ⊢[PRAAx] fstT (sndT y) ≐ k := (congrFst r₂).eqTrans (fst_pair _ _)
  have e₄ : Γ ⊢[PRAAx] sndT (sndT y) ≐ K := (congrSnd r₂).eqTrans (snd_pair _ _)
  refine (family_raw o y).eqTrans ?_
  ipra_congr (characterTable (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
    with [e₁,.eqRefl o,e₂,e₃,e₄] using [subst_characterTable]

/-- The table of `Σ_{o < count q} characterTable q o J k K`. -/
def characterSumTable (q J k K : PTm n) : PTm n :=
  tableSum familyF (familyData q J k K) (count q)

/-- **The error of the model of the nonprincipal part.** For every canonical `z` with
`|z - c| ≤ 1/R`, `R ≥ scheduledRadius (M^e) N`, the table of the sum over the ordinals is within
`count q·derivativeCap(q)·2·N/2^(K+1)` of `characterSum q J k z`, `q = M^e`. -/
theorem character_sum_table_error (M A e J k N R K z : PTm n)
    (hM : Γ ⊢[PRAAx] le two M) (h4 : Γ ⊢[PRAAx] dvd (two*two) M) (he : Γ ⊢[PRAAx] le two e)
    (level : Γ ⊢[PRAAx] le (pw M e) (pw N A))
    (hN : Γ ⊢[PRAAx] le (guardThreshold M A) N)
    (hk : Γ ⊢[PRAAx] le (uniformStage M e J one) k)
    (hk0 : Γ ⊢[PRAAx] le (clock zero) k)
    (hz : Γ ⊢[PRAAx] canonical z)
    (hR : Γ ⊢[PRAAx] le (scheduledRadius (pw M e) N) R)
    (near : Γ ⊢[PRAAx] distanceBounded z (centeredVertex J one zero one zero) one R) :
    Γ ⊢[PRAAx] distanceBounded (characterSum (pw M e) J k z)
      (evaluate (characterSumTable (pw M e) J k K) z)
      (count (pw M e)*
        (PrimeWindowNearOneDerivativeBound.derivativeCap (pw M e)*(two*N))) (unit (succ K)) := by
  let q := pw M e
  let y := familyData q J k K
  let A₀ := PrimeWindowNearOneDerivativeBound.derivativeCap q*(two*N)
  let D := unit (succ K)
  let w := counterexample quotientBody (valueBody familyF) (count q) (quotientData q J k z)
    (pairT y z) A₀ D
  refine table_sum_distance familyF (fun o y => family_length o y) quotientBody (count q)
    (quotientData q J k z) y z A₀ D (unit_positive _) ?_
  let Δ := lt w (count q)::Γ
  have hw : Δ ⊢[PRAAx] lt w (count q) := Prf.hyp0
  have err := character_table_error M A e w J k N R K z hM.wk h4.wk he.wk hw level.wk hN.wk
    (le_trans (guard_stage_le_uniform M e w J one hw) hk.wk) hk0.wk hz.wk hR.wk near.wk
  exact distance_congr (quotient_body_at w q J k z).eqSymm
    (evaluate_congr (family_at w q J k K).eqSymm (.eqRefl z)) (.eqRefl _) (.eqRefl _) err

/-! ## The model -/

/-- The polynomial model of the function of Newman's method:
`1 + (X - c)·(Σ_o characterTable (M^e) o J k K + principalTable M J k' K)`. -/
def newmanModel (M e J k k' K : PTm n) : PTm n :=
  poleFactor (joined (characterSumTable (pw M e) J k K) (principalTable M J k' K))
    (centeredVertex J one zero one zero)

/-- **The value of the model.** -/
theorem newman_model_evaluation (M e J k k' K z : PTm n) :
    Γ ⊢[PRAAx] evaluate (newmanModel M e J k k' K) z ≐
      qadd qone (qmul (qsub z (centeredVertex J one zero one zero))
        (qadd (evaluate (characterSumTable (pw M e) J k K) z)
          (evaluate (principalTable M J k' K) z))) :=
  (pole_factor_evaluation _ _ z).eqTrans
    (qadd_congr (.eqRefl qone) (qmul_congr (.eqRefl _) (joined_evaluation _ _ z)))

/-- **The value of the model at the pole.** -/
theorem newman_model_at_pole (M e J k k' K : PTm n) :
    Γ ⊢[PRAAx] evaluate (newmanModel M e J k k' K) (centeredVertex J one zero one zero) ≐
      qone :=
  (newman_model_evaluation M e J k k' K _).eqTrans
    ((qadd_congr (.eqRefl qone)
      ((qmul_congr (qsub_self _) (.eqRefl _)).eqTrans (qmul_zero_left _))).eqTrans
      (qadd_zero_right qone qone_canonical))

/-- **The function of Newman's method as one plus the displacement times a sum.**
`newmanFunction = 1 + x·(characterSum + (-G')/G)`. -/
theorem newman_function_shape (M e J k k' z : PTm n) :
    Γ ⊢[PRAAx] newmanFunction M e J k k' z ≐
      qadd qone (qmul (qsub z (centeredVertex J one zero one zero))
        (qadd (characterSum (pw M e) J k z)
          (quotient (qnegative (GaussianRationalHornerDerivative.evaluate (source M J k') z))
            (evaluate (source M J k') z)))) := by
  let x := qsub z (centeredVertex J one zero one zero)
  let CS := characterSum (pw M e) J k z
  let D := GaussianRationalHornerDerivative.evaluate (source M J k') z
  let r := reciprocal (evaluate (source M J k') z)
  let a := qmul x CS
  let b := qnegative (qmul x (qmul D r))
  have negative : Γ ⊢[PRAAx] qmul x (qmul (qnegative D) r) ≐ b :=
    (qmul_congr (.eqRefl x) (negative_product D r).eqSymm).eqTrans
      (multiply_negative_right x (qmul D r))
  have expand : Γ ⊢[PRAAx] qmul x (qadd CS (qmul (qnegative D) r)) ≐ qadd a b :=
    (qmul_add x CS (qmul (qnegative D) r)).eqTrans (qadd_congr (.eqRefl a) negative)
  have reorder : Γ ⊢[PRAAx] qadd qone (qadd a b) ≐ qadd a (qadd qone b) :=
    (qadd_associative qone a b).eqSymm.eqTrans
      ((qadd_congr (qadd_commutative qone a) (.eqRefl b)).eqTrans (qadd_associative a qone b))
  exact ((qadd_congr (.eqRefl qone) expand).eqTrans reorder).eqSymm

/-- **The error of the model.** For every canonical `z` with `|z - c| ≤ 1/R`, where
`R ≥ scheduledRadius (M^e) N + principalRadius M J`, the model is within
`(count q·derivativeCap(q)·2·N + derivativeCap M J·16·M)/2^(K+1)` of the function of Newman's
method, `q = M^e`. -/
theorem newman_model_error (M A e J k u N R K z : PTm n)
    (hM : Γ ⊢[PRAAx] le two M) (h4 : Γ ⊢[PRAAx] dvd (two*two) M) (he : Γ ⊢[PRAAx] le two e)
    (level : Γ ⊢[PRAAx] le (pw M e) (pw N A))
    (hN : Γ ⊢[PRAAx] le (guardThreshold M A) N)
    (hk : Γ ⊢[PRAAx] le (uniformStage M e J one) k)
    (hk0 : Γ ⊢[PRAAx] le (clock zero) k)
    (hz : Γ ⊢[PRAAx] canonical z)
    (hR : Γ ⊢[PRAAx] le (scheduledRadius (pw M e) N+principalRadius M J) R)
    (near : Γ ⊢[PRAAx] distanceBounded z (centeredVertex J one zero one zero) one R) :
    Γ ⊢[PRAAx] distanceBounded (newmanFunction M e J k (reportStage M J u) z)
      (evaluate (newmanModel M e J k (reportStage M J u) K) z)
      (count (pw M e)*
          (PrimeWindowNearOneDerivativeBound.derivativeCap (pw M e)*(two*N))+
        PrincipalRightUniformDerivative.derivativeCap M J*(two*poleDenominator M))
      (unit (succ K)) := by
  let x := qsub z (centeredVertex J one zero one zero)
  let D := unit (succ K)
  have hD : Γ ⊢[PRAAx] le one D := unit_positive _
  have hM1 : Γ ⊢[PRAAx] le one M := le_trans Common.one_le_two hM
  have hR₁ : Γ ⊢[PRAAx] le (scheduledRadius (pw M e) N) R := le_trans (le_add_right _ _) hR
  have hR₂ : Γ ⊢[PRAAx] le (principalRadius M J) R := le_trans (le_add_left _ _) hR
  have hR1 : Γ ⊢[PRAAx] le one R :=
    le_trans Common.one_le_two (le_trans (le_add_left two _) hR₂)
  have e₁ := character_sum_table_error M A e J k N R K z hM h4 he level hN hk hk0 hz hR₁ near
  have e₂ := principal_table_error M J u R K z hM1 hz hR₂ near
  have s := GaussianNameArithmetic.sum_distance _ _ _ _ _ _ D hD e₁ e₂
  have hx : Γ ⊢[PRAAx] bounded x one one := bounded_radius_mono_den (le_refl one) hR1 near
  have m := distance_mul_left_one hD hx s
  have t := GaussianNameArithmetic.sum_distance qone qone _ _ zero _ D hD
    (distance_refl_zero qone D hD) m
  exact distance_congr (newman_function_shape M e J k (reportStage M J u) z).eqSymm
    (newman_model_evaluation M e J k (reportStage M J u) K z).eqSymm (by ipra_ring) (.eqRefl _) t

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowTowerModelNewman
