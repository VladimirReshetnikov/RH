import IPRADerivations.Algebra.FiniteSeries.EvaluationLinear
import IPRADerivations.Algebra.FiniteSeries.HomogeneousPower
import IPRADerivations.Algebra.FiniteSeries.EntrySum
import IPRADerivations.Algebra.FiniteSeries.DoubleBelow

/-! # Dependence on a single input degree under linear substitution

At a packed position i, only the homogeneous summand of degree
⌊i / B⌋ contributes, where B is the word block length. Consequently
a cutoff at input degree b becomes a cutoff at position B b.
-/

set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem eval_jet_entry_congr (q F R S d L Z A B i : PTm n)
    (supp : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) q F (wordLength d L) Z)
    (hom : Γ ⊢[PRAAx] wordHomogeneous q F d L one Z)
    (hi : Γ ⊢[PRAAx] lt i (wordLength d L))
    (eq : Γ ⊢[PRAAx] entry A (quo i (wordBlock d L)) ≐ entry B (quo i (wordBlock d L))) :
    let E := evalJet q F R S d (wordLength d L) Z
    Γ ⊢[PRAAx] entry (E A) i ≐ entry (E B) i := by
  refine entry_sum_congr _ _ _ _ _ _ _ _ _ hi ?_
  ipra_enter [_hj] with [supp,hom,hi,eq] using [subst_taylorData,subst_wordLength,
    subst_wordBlock,subst_jetSupport,subst_wordHomogeneous,subst_entry,quo]
  ipra_scope j sh Δ shifting [q,F,R,S,d,L,Z,i]
  have deg := word_homogeneous_linear_power q' F' R' S' d' L' Z' j supp hom
  refine (entry_congr (taylor_body_at _ _ _ _ _ _ _ _ _) (.eqRefl _)).eqTrans ?_
  refine Prf.eqTrans ?_ (entry_congr (taylor_body_at _ _ _ _ _ _ _ _ _) (.eqRefl _)).eqSymm
  ipra_cases (eq_or_ne (quo i' (wordBlock d' L')) j) as [hit,off] with [eq,hi,deg]
  · refine entry_congr (jet_act_congr _ _ _ _ _ ?_ (.eqRefl _)) (.eqRefl _)
    refine (jet_entry _ _).eqTrans (Prf.eqTrans ?_ (jet_entry _ _).eqSymm)
    exact (entry_congr (.eqRefl _) hit.eqSymm).eqTrans (eq.eqTrans (entry_congr (.eqRefl _) hit))
  · refine (word_homogeneous_at _ _ _ _ _ _ _
      (word_homogeneous_act _ _ _ _ _ _ _ _ _ deg) hi off).eqTrans ?_
    exact (word_homogeneous_at _ _ _ _ _ _ _
      (word_homogeneous_act _ _ _ _ _ _ _ _ _ deg) hi off).eqSymm

theorem eval_jet_double_below (q F R S d L Z E W b : PTm n)
    (hq : Γ ⊢[PRAAx] le one q)
    (supp : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) q F (wordLength d L) Z)
    (hom : Γ ⊢[PRAAx] wordHomogeneous q F d L one Z)
    (below : Γ ⊢[PRAAx] doubleBelow q F (succ d) E W b) :
    let N := wordLength d L
    let ev := evalJet q F R S d N Z
    Γ ⊢[PRAAx] doubleBelow q F N (ev E) (ev W) (wordBlock d L * b) := by
  dsimp only
  unfold doubleBelow
  ipra_enter [hi] with [hq,supp,hom,below] using [subst_evalJet,subst_wordLength,
    subst_wordBlock,subst_jetSupport,subst_wordHomogeneous,subst_doubleBelow]
  have row := double_below_at _ _ _ _ _ _ _ below (Division.quo_lt_of_lt_mul (word_block_pos _ _) hi)
  refine .andI (.impI ?_) (.impI ?_)
  · refine (entry_congr (eval_jet_add _ _ _ _ _ _ _ _ _ hq.wk).eqSymm (.eqRefl _)).eqTrans ?_
    exact eval_jet_entry_congr _ _ _ _ _ _ _ _ _ _ supp.wk hom.wk hi.wk
      (row.andE₁.wk.impE (Division.quo_lt_of_lt_mul (word_block_pos _ _) .hyp0))
  · exact eval_jet_entry_congr _ _ _ _ _ _ _ _ _ _ supp.wk hom.wk hi.wk
      (row.andE₂.wk.impE (Division.le_quo_of_mul_le (word_block_pos _ _) .hyp0))

#print axioms eval_jet_entry_congr
#print axioms eval_jet_double_below

end LeanProofs.IPRA.Algebra.FiniteSeries
