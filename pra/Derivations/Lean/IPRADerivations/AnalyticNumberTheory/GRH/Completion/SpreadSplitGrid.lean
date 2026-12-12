import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitSupport
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBlocks

/-! The row address d names the dual matrix with index d/(p−1)
and scalar 1+d%(p−1). Column i names the support word. The
parameter g is an index in the normalized group list. -/

set_option autoImplicit false
set_option maxHeartbeats 220000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit

open_ipra exports
open SpreadSingular
open LeanProofs.IPRA.Analysis.GaussianRationalPermutationSum
  (contract subst_contract boundedRange inverseLaw subst_boundedRange subst_inverseLaw)
open LeanProofs.IPRA.Analysis
open GaussianRationalFiniteSum (sum subst_sum)
open GaussianRationalFubini (row rowBody row_entry)
open SpreadClassMass (entry table subst_table)
open GaussianRationalFubini (columnBody column_entry)
open SpreadClassMass (pred_pos)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def grid (A L X : PTm 2) : PTm 3 :=
  let w := sndT (var 2)
  let z := sndT w
  let k := fstT w
  let p := fstT (fstT k)
  let N := sndT (fstT k)
  let s := sndT k
  let g := groupWord p N s (fstT (var 2))
  let x := inst2 X (quo (var 0) (pred p)) z
  phaseAt p N s (inst2 A (var 1) z) g x (inst2 L (var 1) z) (rem (var 0) (pred p))

theorem grid_at (A L X : PTm 2) (p N s g z d i : PTm n) :
    Γ ⊢[PRAAx] inst3 (grid A L X) d i (pairT g (data p N s z)) ≐
      phaseAt p N s (inst2 A i z) (groupWord p N s g) (inst2 X (quo d (pred p)) z)
        (inst2 L i z) (rem d (pred p)) := by
  change Γ ⊢[PRAAx] Syn.subst ![d,i,pairT g (data p N s z)] (grid A L X) ≐ _
  simp only [grid,subst_phaseAt,subst_inst2,subst_groupWord,quo,rem,subst_ap2,PTm.subst_pred,
    subst_fstT,subst_sndT,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  rw [show Matrix.vecHead (Matrix.vecTail ![i,pairT g (data p N s z)]) = pairT g (data p N s z) from rfl]
  ipra_pair_simp using [data,parameters,subst_phaseAt,subst_groupWord,subst_inst2,subst_ap2]

theorem grid_offset (A L X : PTm 2) (p N s g z i k j : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hj : Γ ⊢[PRAAx] lt j (pred p)) :
    Γ ⊢[PRAAx] inst3 (grid A L X) (pred p * k + j) i (pairT g (data p N s z)) ≐
      phaseAt p N s (inst2 A i z) (groupWord p N s g) (inst2 X k z) (inst2 L i z) j := by
  have e := div_mod_unique_at (Common.pos_of_one_le (pred_pos hp)) (.eqRefl (pred p * k + j)) hj
  refine (grid_at _ _ _ _ _ _ _ _ _ _).eqTrans ?_
  ipra_rw [e.andE₁,e.andE₂] using [subst_phaseAt,subst_inst2]

theorem grid_column (A L X : PTm 2) (p N s g z i H : PTm n) (hp : Γ ⊢[PRAAx] le two p) :
    Γ ⊢[PRAAx] GaussianRationalFubini.column (grid A L X) i (pred p * H) (pairT g (data p N s z)) ≐
      comparisonSum X p N s (inst2 A i z) (groupWord p N s g) (inst2 L i z) H z := by
  refine block_sum _ _ _ _ _ _ _ _ _ _ _ ?_
  unfold blocks oneBlock
  ipra_enter [hk,hj] with [hp] using [subst_phaseAt,subst_inst2,subst_groupWord,subst_data]
  ipra_pair_simp using [subst_inst3]
  exact grid_offset _ _ _ _ _ _ _ _ _ _ _ hp hj

#print axioms grid_at
#print axioms grid_offset
#print axioms grid_column

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit
