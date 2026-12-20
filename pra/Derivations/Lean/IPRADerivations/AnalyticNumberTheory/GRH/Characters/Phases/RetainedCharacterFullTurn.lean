import IPRADerivations.Analysis.Trigonometry.Cyclic.ExponentialRoots.CyclicRootMultiplication
import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Phases.RetainedCharacterCycle

/-!
# Full-turn receiver for the literal character cycle

At the scheduled value precision, a single error at the full turn
implies the whole wrapped multiplication premise of the character
cycle cancellation theorem.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open GeneratedExponentTables (block count)
open NonprincipalTaylorCoefficientProgram (valuePrecision)
open CharacterRootObservation (rootSample)
open CharacterRootPhaseCutoffs (phasePrecisionFloor productBudget)
open CharacterRootWrappedProduct (wrapBudget root_sample_product_mod)
open RetainedCharacterCycle (rootProductBound selectedRoot selectedExponent_range cycleSum packetCycle_bound)
open GaussianRationalReciprocal (qone)
open GaussianRationalMetric (bounded distanceBounded qsub)
open GaussianRationalLowerBounds (lower)

variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace RetainedCharacterFullTurn

theorem root_products_of_full_turn (p h e t A : PTm n)
    (hh : Γ ⊢[PRAAx] le one h) (he : Γ ⊢[PRAAx] lt e h)
    (hp : Γ ⊢[PRAAx] le (phasePrecisionFloor t) p)
    (hturn : Γ ⊢[PRAAx] distanceBounded (rootSample p h h) qone A (pw two t)) :
    Γ ⊢[PRAAx] rootProductBound p h e (wrapBudget A) (pw two t) := by
  ipra_enter [hr] with [hh, he, hp, hturn] using [wrapBudget, productBudget, pw, two, one]
  exact root_sample_product_mod (Syn.shift p) (Syn.shift h) (Syn.shift e) (var 0) (Syn.shift t)
    (Syn.shift A) hh he hr hp hturn

/-- One full-turn estimate and one separation estimate suffice for
the original retained cycle at any adequate sampling precision. -/
theorem cycle_bound_from_full_turn (q a p t A B : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (ha : Γ ⊢[PRAAx] lt a (count q))
    (hB : Γ ⊢[PRAAx] le one B)
    (hp : Γ ⊢[PRAAx] le (phasePrecisionFloor t) p)
    (hturn : let h := fstT (entry (block q) a)
      Γ ⊢[PRAAx] distanceBounded (rootSample p h h) qone A (pw two t))
    (apart : Γ ⊢[PRAAx] lower (qsub (selectedRoot q a p) qone) one B) :
    let T := entry (block q) a
    Γ ⊢[PRAAx] bounded (cycleSum (sndT T) q (fstT T) p)
      (q*wrapBudget A*B) (pw two t) := by
  have he := selectedExponent_range q a hq ha
  have hh := le_trans he.andE₁ (le_of_lt he.andE₂)
  exact packetCycle_bound q a p (wrapBudget A) (pw two t) B hq ha
    (GaussianCoefficientNameBounds.unit_positive t) hB apart
    (root_products_of_full_turn _ _ _ t A hh he.andE₂ hp hturn)

/-- One full-turn estimate and one separation estimate suffice for
the original retained cycle at its scheduled precision. -/
theorem scheduled_cycle_bound_from_full_turn (q a J s j t A B : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (ha : Γ ⊢[PRAAx] lt a (count q))
    (hB : Γ ⊢[PRAAx] le one B)
    (hp : Γ ⊢[PRAAx] le (phasePrecisionFloor t) (valuePrecision q J s j))
    (hturn : let h := fstT (entry (block q) a)
      Γ ⊢[PRAAx] distanceBounded (rootSample (valuePrecision q J s j) h h) qone A (pw two t))
    (apart : Γ ⊢[PRAAx] lower (qsub (selectedRoot q a (valuePrecision q J s j)) qone) one B) :
    let T := entry (block q) a
    Γ ⊢[PRAAx] bounded (cycleSum (sndT T) q (fstT T) (valuePrecision q J s j))
      (q*wrapBudget A*B) (pw two t) :=
  cycle_bound_from_full_turn q a (valuePrecision q J s j) t A B hq ha hB hp hturn apart

end RetainedCharacterFullTurn

namespace CharacterCyclicRootMultiplication

open CharacterMachinFullTurnPeriod (full_turn_sample_bound)
open RetainedCharacterFullTurn (cycle_bound_from_full_turn)

/-- At adequate sampling precision the selected-root separation is
the only remaining root estimate for the actual cycle. -/
theorem cycle_bound_of_separation (q a p t B : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (ha : Γ ⊢[PRAAx] lt a (count q))
    (hB : Γ ⊢[PRAAx] le one B)
    (hp : Γ ⊢[PRAAx] le (phasePrecisionFloor t) p)
    (apart : Γ ⊢[PRAAx] lower (qsub (selectedRoot q a p) qone) one B) :
    let T := entry (block q) a
    Γ ⊢[PRAAx] bounded (cycleSum (sndT T) q (fstT T) p)
      (q*cyclicProductBudget*B) (pw two t) := by
  have erange := selectedExponent_range q a hq ha
  have hh := le_trans erange.andE₁ (le_of_lt erange.andE₂)
  exact cycle_bound_from_full_turn q a p t _ B hq ha hB hp
    (full_turn_sample_bound _ _ t hh hp) apart

/-- At adequate sampling precision the selected-root separation is
the only remaining root estimate for the actual scheduled cycle. -/
theorem scheduled_cycle_bound_of_separation (q a J s j t B : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (ha : Γ ⊢[PRAAx] lt a (count q))
    (hB : Γ ⊢[PRAAx] le one B)
    (hp : Γ ⊢[PRAAx] le (phasePrecisionFloor t) (valuePrecision q J s j))
    (apart : Γ ⊢[PRAAx] lower (qsub (selectedRoot q a (valuePrecision q J s j)) qone) one B) :
    let T := entry (block q) a
    Γ ⊢[PRAAx] bounded (cycleSum (sndT T) q (fstT T) (valuePrecision q J s j))
      (q*cyclicProductBudget*B) (pw two t) :=
  cycle_bound_of_separation q a (valuePrecision q J s j) t B hq ha hB hp apart

end CharacterCyclicRootMultiplication

end LeanProofs.IPRA.AnalyticNumberTheory.GRH
