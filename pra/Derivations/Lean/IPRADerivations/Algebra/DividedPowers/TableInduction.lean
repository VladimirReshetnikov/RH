import IPRADerivations.Algebra.DividedPowers.TableVanishing
import IPRADerivations.Algebra.DividedPowers.TableShift
import IPRADerivations.Algebra.DividedPowers.TableRestriction

/-! # Simultaneous vanishing of two tables by bounded induction

Package the two reduced codes as a pair. Its equality to the
pair of zero tables is quantifier free. At the step we may work
in the divided-power ring of the enlarged context. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.TableRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded sequence_eq_of_entries)
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

variable (c : TableContext Γ)

theorem of_table_pair_zero (V W : PTm n) :
    (ofTable c V = 0 ∧ ofTable c W = 0) ↔
    (Γ ⊢[PRAAx] pairT (reduceTable c V) (reduceTable c W) ≐
      pairT (jetZero c.q c.F c.N) (jetZero c.q c.F c.N)) := by
  rw [of_table_zero_iff, of_table_zero_iff]
  exact ⟨fun h => Common.congrPairT h.1 h.2, fun h =>
    ⟨(fst_pair _ _).eqSymm.eqTrans h.fstE, (snd_pair _ _).eqSymm.eqTrans h.sndE⟩⟩

private theorem empty_reduction (X : PTm n) :
    Γ ⊢[PRAAx] reduceTable (atLength c zero) X ≐ jetZero c.q c.F zero := by
  refine sequence_eq_of_entries _ _ _ _ _ ?_
  ipra_enter [hi] using [subst_jetAct,subst_jetZero,subst_coeffUnit]
  exact lt_zero_absurd _ hi

theorem table_pair_induct (V W : PTm n)
    (step : ∀ (φ ψ : Fm PTm (n+1)) (i : PTm (n+1)),
      let b := shifted c φ ψ
      let v := Syn.shift V
      let w := Syn.shift W
      (φ :: ψ :: Γ.map Fm.shift ⊢[PRAAx] le i b.N) →
      ofTable (atLength b i) v = 0 → ofTable (atLength b i) w = 0 →
      ofTable (atLength b (succ i)) v = 0 ∧ ofTable (atLength b (succ i)) w = 0) :
    ofTable (atLength c (succ c.N)) V = 0 ∧ ofTable (atLength c (succ c.N)) W = 0 := by
  apply (of_table_pair_zero (atLength c (succ c.N)) V W).2
  change Γ ⊢[PRAAx] pairT (jetAct c.q c.F c.R c.S (succ c.N) (coeffUnit c.q c.F c.R c.S) V)
    (jetAct c.q c.F c.R c.S (succ c.N) (coeffUnit c.q c.F c.R c.S) W) ≐
    pairT (jetZero c.q c.F (succ c.N)) (jetZero c.q c.F (succ c.N))
  ipra_induct_upto (succ c.N) using [subst_jetAct, subst_coeffUnit, subst_jetZero]
  · exact Common.congrPairT (empty_reduction c V) (empty_reduction c W)
  · ipra_step [ih,hi] using [subst_jetAct, subst_coeffUnit, subst_jetZero, Syn.shift]
    have pair := (of_table_pair_zero (atLength (shifted c _ _) (var 0)) (Syn.shift V) (Syn.shift W)).2 ih
    have next := step _ _ (var 0) (Common.le_of_lt_succ hi) pair.1 pair.2
    exact (of_table_pair_zero (atLength (shifted c _ _) (succ (var 0))) (Syn.shift V) (Syn.shift W)).1 next

#print axioms of_table_pair_zero
#print axioms table_pair_induct

end LeanProofs.IPRA.Algebra.DividedPowers.TableRing
