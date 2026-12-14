import IPRADerivations.Algebra.FiniteSeries.EvaluationDegree
import IPRADerivations.Algebra.FiniteSeries.EvaluationMonomial
import IPRADerivations.Algebra.FiniteSeries.LinearOrder

/-! # A coefficient formula for evaluation on a linear form

To compute a position of degree j, replace the input by its j-th
monomial. Its evaluation is the corresponding coefficient times Z^j.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem eval_jet_linear_entry (q F R S d L Z A i : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (supp : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) q F (wordLength d L) Z)
    (hom : Γ ⊢[PRAAx] wordHomogeneous q F d L one Z)
    (hi : Γ ⊢[PRAAx] lt i (wordLength d L)) :
    let N := wordLength d L
    let j := quo i (wordBlock d L)
    Γ ⊢[PRAAx] entry (evalJet q F R S d N Z A) i ≐
      coeffMul q F R S (entry A j) (entry (jetPower q F R S N Z j) i) := by
  have hj := Division.quo_lt_of_lt_mul (word_block_pos d L) hi
  refine (eval_jet_entry_congr _ _ _ _ _ _ _ _ _ _ supp hom hi
    (jet_monomial_hit q F _ _ _ _ hj (.eqRefl _)).eqSymm).eqTrans ?_
  have low := word_linear_vanish _ _ _ _ _ hom
  exact (entry_congr (eval_jet_monomial _ _ _ _ _ _ _ _ _ _ hq hF hR low (le_refl _))
    (.eqRefl _)).eqTrans (jet_act_at _ _ _ _ _ _ _ _ hi)

theorem taylor_at_linear_entry (f : PTm 2) (q F R S d L Z x i : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (supp : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) q F (wordLength d L) Z)
    (hom : Γ ⊢[PRAAx] wordHomogeneous q F d L one Z)
    (hi : Γ ⊢[PRAAx] lt i (wordLength d L)) :
    let N := wordLength d L
    let j := quo i (wordBlock d L)
    Γ ⊢[PRAAx] entry (taylorAt f q F R S N (succ d) Z x) i ≐
      coeffMul q F R S (inst2 f j x) (entry (jetPower q F R S N Z j) i) := by
  refine (entry_congr (eval_jet_sequence f _ _ _ _ _ _ _ _).eqSymm (.eqRefl _)).eqTrans ?_
  refine (eval_jet_linear_entry _ _ _ _ _ _ _ _ _ hq hF hR supp hom hi).eqTrans ?_
  exact mul_pair_congr _ _ _ _ (sequence_decode f
    (Division.quo_lt_of_lt_mul (word_block_pos d L) hi)) (.eqRefl _)

#print axioms eval_jet_linear_entry
#print axioms taylor_at_linear_entry

end LeanProofs.IPRA.Algebra.FiniteSeries
