import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PrimeWindowTowerCharactersPointwise
import IPRADerivations.Analysis.Polynomials.Representation.GaussianRationalPolynomialBuffers

/-!
# The sum of a family of coefficient tables

Let `F : PR 2` be a primitive recursive function whose value `ap2 F o y` is a coefficient table,
for an index `o` and a parameter `y`, and suppose that all these tables have the length of the
table with the index zero. `tableSum F y t` is the coefficient table, of that length, of the sum of
the tables with the indices `o < t`.

* `table_sum_evaluation`: at every Gaussian rational `z`,

      evaluate (tableSum F y t) z = Σ_{o < t} evaluate (ap2 F o y) z,

  the right side being `GaussianRationalFiniteSum.sum (valueBody F) t (pairT y z)`.
* `table_sum_distance`: if a body `g` is within `A/D` of the value of the table `ap2 F w y` at `z`,
  at the index `w` computed by `PrimeWindowTowerCharactersPointwise.counterexample`, then the sum
  of `g` over `i < N` is within `N·A/D` of the value of `tableSum F y N` at `z`.

The hypothesis on the lengths is a statement for all terms in all contexts, so that it can be
used under the binder of the induction.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowTowerModelTableSum

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalFiniteSum (sum)
open GaussianRationalHorner (evaluate)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalPolynomialBuffers (added added_evaluation added_length zeros zeros_evaluation
  zeros_length)
open GaussianRationalSyntheticDivision (qadd_congr)
open GaussianRationalTranslation (evaluate_congr)
open PrimeWindowTowerCharactersPointwise (counterexample sum_distance_of_counterexample)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- One step: add the table with the index `var 0` to the stage `var 1`; `var 2` is the
parameter. -/
def stepBody (F : PR 2) : PTm 3 :=
  added (var 1) (ap2 F (var 0) (var 2)) (length (ap2 F zero (var 2)))

def stageF (F : PR 2) : PR 2 := rec2 (zeros (length (ap2 F zero (var 0))) : PTm 1) (stepBody F)

/-- The coefficient table of the sum of the tables `ap2 F o y` over `o < t`. -/
def tableSum (F : PR 2) (y t : PTm n) : PTm n := ap2 (stageF F) t y

/-- The value at `sndT (var 1)` of the table with the index `var 0` and the parameter
`fstT (var 1)`. -/
def valueBody (F : PR 2) : PTm 2 := evaluate (ap2 F (var 0) (fstT (var 1))) (sndT (var 1))

ipra_subst tableSum

theorem table_sum_zero (F : PR 2) (y : PTm n) :
    Γ ⊢[PRAAx] tableSum F y zero ≐ zeros (length (ap2 F zero y)) := by
  simpa [tableSum,stageF] using
    rec2_zero (Γ := Γ) (zeros (length (ap2 F zero (var 0))) : PTm 1) (stepBody F) y

theorem table_sum_succ (F : PR 2) (y t : PTm n) :
    Γ ⊢[PRAAx] tableSum F y (succ t) ≐
      added (tableSum F y t) (ap2 F t y) (length (ap2 F zero y)) := by
  simpa [tableSum,stageF,stepBody] using
    rec2_succ (Γ := Γ) (zeros (length (ap2 F zero (var 0))) : PTm 1) (stepBody F) t y

theorem table_sum_length (F : PR 2) (y t : PTm n) :
    Γ ⊢[PRAAx] length (tableSum F y t) ≐ length (ap2 F zero y) := by
  refine .orE (zero_or_succ t) ?_ ?_
  · exact (congrFst ((congrAp2 (stageF F) Prf.hyp0 (.eqRefl y)).eqTrans
      (table_sum_zero F y))).eqTrans (zeros_length _)
  · exact (congrFst ((congrAp2 (stageF F) Prf.hyp0 (.eqRefl y)).eqTrans
      (table_sum_succ F y (pred t)))).eqTrans (added_length _ _ _)

theorem value_body_at (F : PR 2) (o y z : PTm n) :
    Γ ⊢[PRAAx] inst2 (valueBody F) o (pairT y z) ≐ evaluate (ap2 F o y) z := by
  have read : inst2 (valueBody F) o (pairT y z) =
      evaluate (ap2 F o (fstT (pairT y z))) (sndT (pairT y z)) := by
    change Syn.subst ![o,pairT y z] (valueBody F) = _
    simp only [valueBody,GaussianRationalHorner.subst_evaluate,subst_ap2,subst_fstT,subst_sndT,
      Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  rw [read]
  exact evaluate_congr (congrAp2 F (.eqRefl o) (fst_pair y z)) (snd_pair y z)

/-- The statement of the evaluation at the cap `t`. -/
def evaluationLaw (F : PR 2) (y z t : PTm n) : Fm PTm n :=
  evaluate (tableSum F y t) z ≐ sum (valueBody F) t (pairT y z)

ipra_subst evaluationLaw

private theorem step (F : PR 2)
    (hlen : ∀ {m : ℕ} {Δ : List (Fm PTm m)} (o y : PTm m),
      Δ ⊢[PRAAx] length (ap2 F o y) ≐ length (ap2 F zero y))
    (y z t : PTm n) (ih : Γ ⊢[PRAAx] evaluationLaw F y z t) :
    Γ ⊢[PRAAx] evaluationLaw F y z (succ t) :=
  (evaluate_congr (table_sum_succ F y t) (.eqRefl _)).eqTrans
    ((added_evaluation _ _ _ z (table_sum_length F y t) (hlen t y)).eqTrans
      ((qadd_congr ih (value_body_at F t y z).eqSymm).eqTrans (GaussianRationalFiniteSum.sum_succ _ _ _).eqSymm))

/-- **The value of the sum of the tables.** -/
theorem table_sum_evaluation (F : PR 2)
    (hlen : ∀ {m : ℕ} {Δ : List (Fm PTm m)} (o y : PTm m),
      Δ ⊢[PRAAx] length (ap2 F o y) ≐ length (ap2 F zero y))
    (y t z : PTm n) :
    Γ ⊢[PRAAx] evaluate (tableSum F y t) z ≐ sum (valueBody F) t (pairT y z) := by
  have all : Γ ⊢[PRAAx] .all (evaluationLaw F (Syn.shift y) (Syn.shift z) (var 0)) := by
    ipra_qfind (by trivial) [subst_evaluationLaw]
    · exact (evaluate_congr (table_sum_zero F y) (.eqRefl _)).eqTrans
        ((zeros_evaluation _ z).eqTrans (GaussianRationalFiniteSum.sum_zero _ _).eqSymm)
    · exact step F hlen _ _ _ Prf.hyp0
  have gate : Γ ⊢[PRAAx] evaluationLaw F y z t := by
    simpa only [subst_evaluationLaw,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift] using
      all.allE t
  exact gate

/-- **The sum of a body against the sum of the tables.** If the body `g` at the computed index
`w` is within `A/D` of the value at `z` of the table with that index, then the sum of `g` over
`i < N` is within `N·A/D` of the value of `tableSum F y N` at `z`. -/
theorem table_sum_distance (F : PR 2)
    (hlen : ∀ {m : ℕ} {Δ : List (Fm PTm m)} (o y : PTm m),
      Δ ⊢[PRAAx] length (ap2 F o y) ≐ length (ap2 F zero y))
    (g : PTm 2) (N x y z A D : PTm n) (hD : Γ ⊢[PRAAx] le one D)
    (h : (lt (counterexample g (valueBody F) N x (pairT y z) A D) N::Γ) ⊢[PRAAx]
      distanceBounded (inst2 g (counterexample g (valueBody F) N x (pairT y z) A D) x)
        (evaluate (ap2 F (counterexample g (valueBody F) N x (pairT y z) A D) y) z) A D) :
    Γ ⊢[PRAAx] distanceBounded (sum g N x) (evaluate (tableSum F y N) z) (N*A) D :=
  distance_congr (.eqRefl _) (table_sum_evaluation F hlen y N z).eqSymm (.eqRefl _) (.eqRefl _)
    (sum_distance_of_counterexample g (valueBody F) N x (pairT y z) A D hD
      (distance_congr (.eqRefl _) (value_body_at F _ y z).eqSymm (.eqRefl _) (.eqRefl _) h))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowTowerModelTableSum
