import IPRADerivations.Analysis.RationalArithmetic.Spans.RankAndAnnihilators.RationalAnnihilatorColumn
import IPRADerivations.Core.EvalTactics

/-! Shift the computed monic relation of degree d to degree m.
The first m−d coefficients are zero. The remaining d coefficients
are the negatives of the original lower coefficients. -/

set_option autoImplicit false
set_option maxHeartbeats 240000

namespace LeanProofs.IPRA.Analysis.RationalAnnihilatorShift

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianRationalHorner (qzero)
open GaussianRationalMetric (qnegative)
open RationalAnnihilatorImage (degree degree_bound weights)
open RationalArithmetic (select select_zero select_one negative)
open RationalGaussianEmbedding (embed scalarZero embed_zero embed_congr embed_negative)
open RationalOriginalAnnihilator (vector)
open RationalPolynomialGaussianEmbedding (coefficient_lookup)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def offset (A m : PTm n) := monus m (degree A m)
def value (v t i : PTm n) := select (eqb (monus t i) zero) scalarZero (negative (entry v (monus i t)))
def body : PTm 2 := value (fstT (var 1)) (sndT (var 1)) (var 0)
def list (A m : PTm n) := sequence body m (pairT (vector A m (succ m)) (offset A m))

ipra_subst offset
ipra_subst value
ipra_subst list

theorem split (A m : PTm n) : Γ ⊢[PRAAx] m ≐ offset A m + degree A m :=
  (eq_add_of_le (degree_bound A m)).eqTrans (add_comm _ _)

theorem offset_bound (A m : PTm n) : Γ ⊢[PRAAx] le (offset A m) m :=
  le_congr (.eqRefl _) (split A m).eqSymm (le_add_right _ _)

theorem in_range (A m j : PTm n) (hj : Γ ⊢[PRAAx] lt j (degree A m)) :
    Γ ⊢[PRAAx] lt (offset A m+j) m :=
  le_congr (add_succ _ _) (split A m).eqSymm (add_le_add_left _ hj)

theorem lookup (A m i : PTm n) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] entry (list A m) i ≐ value (vector A m (succ m)) (offset A m) i := by
  refine (sequence_decode body (x := pairT (vector A m (succ m)) (offset A m)) hi).eqTrans ?_
  ipra_eval [body]

theorem before (A m i : PTm n) (hi : Γ ⊢[PRAAx] lt i (offset A m)) :
    Γ ⊢[PRAAx] entry (list A m) i ≐ scalarZero := by
  have h : Γ ⊢[PRAAx] neg (monus (offset A m) i ≐ zero) :=
    .impI (le_lt_absurd _ Prf.hyp0 hi.wk)
  exact (lookup A m i (le_trans hi (offset_bound _ _))).eqTrans (select_zero _ _ _ (eqb_of_ne h))

theorem after (A m j : PTm n) (hj : Γ ⊢[PRAAx] lt j (degree A m)) :
    Γ ⊢[PRAAx] entry (list A m) (offset A m+j) ≐ negative (entry (vector A m (succ m)) j) :=
  (lookup A m _ (in_range _ _ _ hj)).eqTrans
    ((select_one _ _ _ (eqb_of_eq (monus_add _ _))).eqTrans
      (RationalAlgebra.negative_congr (entry_congr (.eqRefl _) (add_monus' _ _))))

theorem embedded (A m j : PTm n) (hj : Γ ⊢[PRAAx] lt j (degree A m)) :
    Γ ⊢[PRAAx] embed (entry (list A m) (offset A m+j)) ≐ qnegative (entry (weights A m) j) :=
  (embed_congr (after A m j hj)).eqTrans ((embed_negative _).eqTrans
    (RationalGaussianEmbedding.negative_congr (coefficient_lookup _ _ j
      (le_trans hj (le_trans (degree_bound A m) (le_succ_self m)))).eqSymm))

#print axioms before
#print axioms embedded

end LeanProofs.IPRA.Analysis.RationalAnnihilatorShift
