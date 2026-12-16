import IPRADerivations.Analysis.Polynomials.Elimination.RowReduction.GaussianRationalEliminationLoop
import IPRADerivations.Core.InductTactics
import IPRADerivations.Core.RewriteTactics

/-! Convert the nested greedy history to a chronological list. A
primitive-recursive table stores the lists for all smaller codes.
The predecessor of succ ⟨c,j⟩ is c and lies in that table. -/

set_option autoImplicit false
set_option maxHeartbeats 440000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadTranslateTuple

open_ipra
open LeanProofs.IPRA.Analysis.GaussianRationalMonicReduction
  (singleton singleton_length subst_singleton)
open LeanProofs.IPRA.Analysis.GaussianRationalEliminationLoop (append_last)
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel sel_zero sel_one)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition
  (length empty append subst_length subst_empty subst_append empty_length append_length
    append_left entry_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def push (c j : PTm n) := succ (pairT c j)

private def record (k a : PTm n) :=
  sel (eqb k zero) empty
    (append (entry a (fstT (pred k))) (singleton (sndT (pred k))))

private def step : PTm 3 := append (var 1) (singleton (record (var 0) (var 1)))

private def cache (k : PTm n) := ap2 (rec2 empty step) k zero

def labels (c : PTm n) := entry (cache (succ c)) c

ipra_subst push
ipra_subst record [sel]
ipra_subst cache
ipra_subst labels

private theorem update (k : PTm n) :
    Γ ⊢[PRAAx] cache (succ k) ≐ append (cache k) (singleton (record k (cache k))) := by
  simpa only [cache,step,subst_append,subst_singleton,subst_record,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one] using rec2_succ (Γ := Γ) empty step k zero

private theorem count (k : PTm n) : Γ ⊢[PRAAx] length (cache k) ≐ k := by
  ipra_induct k using [subst_length,subst_cache]
  · have eq : Γ ⊢[PRAAx] cache zero ≐ empty := by
      simpa only [cache,subst_empty] using rec2_zero (Γ := Γ) empty step zero
    exact (congrFst eq).eqTrans empty_length
  · ipra_step [ih] using [subst_length,subst_cache]
    exact (congrFst (update _)).eqTrans ((append_length _ _).eqTrans
      ((congrAdd ih (singleton_length _)).eqTrans (succ_eq_add_one _).eqSymm))

private theorem stable (k a : PTm n) :
    Γ ⊢[PRAAx] entry (cache (succ k+a)) k ≐ labels k := by
  ipra_induct a using [subst_cache,subst_labels,subst_entry]
  · exact entry_congr (congrAp2 _ (add_zero _) (.eqRefl _)) (.eqRefl _)
  · ipra_step [ih] using [subst_cache,subst_labels,subst_entry]
    ipra_rw [add_succ] using [subst_entry,subst_cache]
    refine (entry_congr (update _) (.eqRefl _)).eqTrans (Prf.eqTrans ?_ ih)
    exact append_left (lt_congr (.eqRefl _) (count _).eqSymm (le_add_right _ _))

private theorem latest (k : PTm n) : Γ ⊢[PRAAx] labels k ≐ record k (cache k) :=
  (entry_congr (update k) (count k).eqSymm).eqTrans (append_last _ _)

theorem nil : Γ ⊢[PRAAx] labels (zero : PTm n) ≐ empty :=
  (latest _).eqTrans (sel_one (eqb_of_eq (.eqRefl _)))

theorem pushed (c j : PTm n) :
    Γ ⊢[PRAAx] labels (push c j) ≐ append (labels c) (singleton j) := by
  have nonzero : Γ ⊢[PRAAx] neg (push c j ≐ zero) := .impI (succ_ne_zero Prf.hyp0)
  have eq : Γ ⊢[PRAAx] push c j ≐ succ c+(c+j)*(c+j) := by unfold push pairT; ipra_ring
  have past := (entry_congr (congrAp2 (rec2 empty step) eq (.eqRefl zero)) (.eqRefl c)).eqTrans
    (stable c _)
  refine (latest _).eqTrans ((sel_zero (eqb_of_ne nonzero)).eqTrans ?_)
  ipra_rw [(congrFst (pred_succ (pairT c j))).eqTrans (fst_pair _ _),
    (congrSnd (pred_succ (pairT c j))).eqTrans (snd_pair _ _),past]
    using [subst_append,subst_singleton,subst_entry]

theorem size (c j : PTm n) :
    Γ ⊢[PRAAx] length (labels (push c j)) ≐ succ (length (labels c)) :=
  (congrFst (pushed c j)).eqTrans ((append_length _ _).eqTrans
    ((congrAdd (.eqRefl _) (singleton_length _)).eqTrans (succ_eq_add_one _).eqSymm))

theorem earlier (c j i : PTm n) (hi : Γ ⊢[PRAAx] lt i (length (labels c))) :
    Γ ⊢[PRAAx] entry (labels (push c j)) i ≐ entry (labels c) i :=
  (entry_congr (pushed c j) (.eqRefl _)).eqTrans (append_left hi)

theorem last (c j : PTm n) :
    Γ ⊢[PRAAx] entry (labels (push c j)) (length (labels c)) ≐ j :=
  (entry_congr (pushed c j) (.eqRefl _)).eqTrans (append_last _ _)

#print axioms pushed

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadTranslateTuple
