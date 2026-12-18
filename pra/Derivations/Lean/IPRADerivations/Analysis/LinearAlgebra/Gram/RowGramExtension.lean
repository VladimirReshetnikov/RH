import IPRADerivations.Core.InductTactics
import IPRADerivations.Core.RewriteTactics
import IPRADerivations.Analysis.LinearAlgebra.Gram.RowGramPivotStep
import IPRADerivations.Analysis.LinearAlgebra.Gram.RowGramTrackedColumn

/-! Adjoining a single column raises the weighted Gram determinant
by at most its squared length as a factor. Backwards induction along
the row elimination table keeps the original leading minor intact. -/

set_option autoImplicit false
set_option maxHeartbeats 480000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGramExtension

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianScalarIdentityDeterminant (identityEntries identity_det_of_entries)
open RationalAlgebra (multiply_congr)
open RationalArgmin (rationalLE_congr reflexive)
open RationalGaussianEmbedding (scalarOne embed_one)
open RationalScalarPowerGaussianEmbedding (power_zero power_succ)
open TerminalGramPivot (extendsBy subst_extendsBy step)
open TerminalRowGramDiagonal (diagonalValue)
open TerminalRowGramHadamardStep (empty_gram_bound weighted_gram_hadamard_step)
open TerminalRowGramPivotDeterminant (residualColumns subst_residualColumns)
open TerminalRowGramPivotOrder (determinantValue)
open TerminalRowGramTrackedColumn (table table_zero table_succ subst_table)
open TerminalRowWeightedGram (weightedGram)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem empty (w : PTm 2) (A b x : PTm n) :
    Γ ⊢[PRAAx] determinantValue w A b zero x ≐ scalarOne := by
  let G := weightedGram w A b zero x
  have h : Γ ⊢[PRAAx] identityEntries G zero :=
    .allI (.impI (by simp [Syn.shift]; exact lt_zero_absurd _ Prf.hyp0))
  exact (congrFst (identity_det_of_entries G zero h)).eqTrans
    (((congrFst embed_one).eqSymm.eqTrans (fst_pair _ _)).eqTrans
      (RationalNormalForm.normalize_fixed_point _ (RationalNormalForm.normalize_well_formed _ _ (le_refl one))))

theorem first (w : PTm 2) (A b x : PTm n) : Γ ⊢[PRAAx] extendsBy w A b zero x := by
  let d := diagonalValue w A b x zero
  have bound := weighted_gram_hadamard_step (Γ := Γ) w A b zero x d (reflexive _)
    (empty_gram_bound w _ _ _ _)
  exact rationalLE_congr (.eqRefl _) ((power_succ d zero).eqTrans
    (multiply_congr ((power_zero d).eqTrans (empty w A b x).eqSymm) (.eqRefl _))) bound

def stage (w : PTm 2) (A b k x i : PTm n) := table w A b (succ k) x (monus k i)
def bound (w : PTm 2) (A b k x i : PTm n) := extendsBy w (stage w A b k x i) b i x

ipra_subst stage
ipra_subst bound

theorem project (w : PTm 2) (A b k x i : PTm n) (hi : Γ ⊢[PRAAx] lt i k) :
    Γ ⊢[PRAAx] stage w A b k x i ≐ residualColumns w (stage w A b k x (succ i)) b (succ i) x := by
  let s := monus k (succ i)
  have ht : Γ ⊢[PRAAx] monus k i ≐ succ s := Common.monus_succ_of_lt hi
  have width : Γ ⊢[PRAAx] monus (succ k) (succ s) ≐ succ i :=
    (succ_monus_succ k s).eqTrans (Common.monus_monus_of_le hi)
  refine Prf.eqTrans (t := table w A b (succ k) x (succ s)) ?_ ?_
  · unfold stage
    ipra_congr (table w (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
      with [.eqRefl A,.eqRefl b,.eqRefl (succ k),.eqRefl x,ht] using [subst_table]
  · refine (table_succ w A b (succ k) x s).eqTrans ?_
    ipra_congr (residualColumns w (var 0) (var 1) (var 2) (var 3) : PTm 4)
      with [.eqRefl (stage w A b k x (succ i)),.eqRefl b,width,.eqRefl x] using [subst_residualColumns,stage,s]

theorem backward (w : PTm 2) (A b k x i : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (hi : Γ ⊢[PRAAx] lt i k)
    (ih : Γ ⊢[PRAAx] bound w A b k x i) : Γ ⊢[PRAAx] bound w A b k x (succ i) := by
  apply step w _ b i x hb
  unfold bound at ih
  ipra_rw [project w A b k x i hi] at ih using [subst_extendsBy]
  exact ih

theorem extension (w : PTm 2) (A b k x : PTm n) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] extendsBy w A b k x := by
  have each (j : PTm n) (hj : Γ ⊢[PRAAx] le j k) : Γ ⊢[PRAAx] bound w A b k x j := by
    ipra_induct_upto j (by exact le_QF _ _) using [subst_bound]
    · exact first w _ _ _
    · ipra_step [ih,hi] with [hb,hj] using [subst_bound]
      exact backward w _ _ _ _ _ hb (le_trans hi hj) ih
  have result := each k (le_refl _)
  unfold bound stage at result
  ipra_rw [monus_self k,table_zero w A b (succ k) x] at result using [subst_extendsBy,subst_table]
  exact result

#print axioms extension

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGramExtension

namespace LeanProofs.IPRA.Analysis.RowGramExtension

export LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGramExtension
  (empty first stage bound subst_stage subst_bound project backward extension)

end LeanProofs.IPRA.Analysis.RowGramExtension
