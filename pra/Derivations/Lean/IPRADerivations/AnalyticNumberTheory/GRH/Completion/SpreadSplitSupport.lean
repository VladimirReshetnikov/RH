import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitAction
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.SpreadSplitRestriction
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitAffine

/-! Read the group indices of the matrices I+A. If the
character is zero off this list, every correlation row can
be computed on the same list. -/

set_option autoImplicit false
set_option maxHeartbeats 195000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit

open_ipra exports
open SpreadSingular
open LeanProofs.IPRA.Analysis.GaussianRationalPermutationSum
  (contract subst_contract boundedRange inverseLaw subst_boundedRange subst_inverseLaw)
open LeanProofs.IPRA.Analysis
open GaussianRationalFiniteSum (sum subst_sum)
open GaussianRationalFubini (row rowBody row_entry)
open SpreadClassMass (entry table subst_table)
open GaussianRationalConjugation (point_congr point_zero)
open GaussianRationalSyntheticDivision (qmul_congr qmul_zero_left)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def data (p N s z : PTm n) := pairT (parameters p N s) z

def indices (A : PTm 2) : PTm 2 :=
  let t := fstT (var 1)
  affineRank (fstT (fstT t)) (sndT (fstT t)) (sndT t) (inst2 A (var 0) (sndT (var 1)))

def sample (A Y : PTm 2) := selected (rowBody (entry Y conjugate)) (indices A)

def groupRow (p N s g y : PTm n) :=
  pairT g (table (survivors p N s) (parameters p N s) y)

ipra_subst data
ipra_subst groupRow

theorem index_at (A : PTm 2) (p N s z i : PTm n) :
    Γ ⊢[PRAAx] inst2 (indices A) i (data p N s z) ≐ affineRank p N s (inst2 A i z) := by
  change Γ ⊢[PRAAx] Syn.subst ![i,data p N s z] (indices A) ≐ _
  simp only [indices,subst_affineRank,subst_inst2,subst_fstT,subst_sndT,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_pair_simp using [data,parameters,subst_affineRank,subst_inst2]

theorem sample_at (A Y : PTm 2) (p N s g y z i : PTm n) :
    let t := table (survivors p N s) (parameters p N s) y
    Γ ⊢[PRAAx] inst2 (sample A Y) i (pairT (data p N s z) (groupRow p N s g y)) ≐
      inst3 (entry Y conjugate) g (affineRank p N s (inst2 A i z)) t := by
  intro t
  refine (selected_at _ _ _ _ _).eqTrans ?_
  exact (row_entry _ _ _ _).eqTrans (congrInst3 _ (.eqRefl _) (index_at _ _ _ _ _ _) (.eqRefl _))

theorem support_sum (A Y Q : PTm 2) (p N s V g y z : PTm n) :
    let w := data p N s z
    let G := survivors p N s
    (Γ ⊢[PRAAx] slots (indices A) Q V G w) →
    (Γ ⊢[PRAAx] vanishesOff Y Q V G w y) →
    (Γ ⊢[PRAAx] sum (sample A Y) V (pairT w (groupRow p N s g y)) ≐
      row (entry Y conjugate) g G (table G (parameters p N s) y)) := by
  intro w G h off
  refine restrict_sum _ _ Q _ _ _ _ h ?_
  unfold vanishesOff groupRow
  ipra_enter [hj,ho] with [off] using [subst_vanishesOff,subst_table,subst_parameters,subst_survivors]
  have e := off_at _ _ _ _ _ _ _ off hj ho
  have q := (point_congr e).eqTrans point_zero
  ipra_pair_simp using [subst_inst3]
  refine (SpreadClassMass.entry_at _ _ _ _ _ _ _).eqTrans ?_
  exact (qmul_congr q (.eqRefl _)).eqTrans (qmul_zero_left _)

#print axioms index_at
#print axioms sample_at
#print axioms support_sum

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit
