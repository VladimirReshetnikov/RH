import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Bordering.TerminalBorderingColumns
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Mangoldt.WeightedMangoldt
import IPRADerivations.Foundations.RuntimePermutationInverse
import IPRADerivations.Core.BinderTactics
import IPRADerivations.Core.LogicTactics
import IPRADerivations.Core.OrderTactics
import IPRADerivations.Core.RewriteTactics

/-!
# The removed-row exponent of an actual bordered Leibniz word

The surviving prefix avoids the removed row. For each restored box,
invert the runtime permutation word to find its matched column. The
largest possible position is the last one. The natural power sums encode the projected row
exponents of a term and of the top choice in the same radix.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalBorderingProjectedExponent

open_ipra exports
open LeanProofs.ConciseIPRA.PTm (succ)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit count words subst_words retained_bound
  retained_valid checker_reflection)
open LeanProofs.IPRA.Foundations.RuntimePermutationInverse (preimage preimage_spec subst_preimage)
open LeanProofs.IPRA.AnalyticNumberTheory.WeightedMangoldt (pw_lt_exp)
open TerminalBorderingColumns (columnCount heightAt shorterHeight removed exponentRadix
  subst_heightAt subst_shorterHeight subst_removed subst_exponentRadix subst_columnCount
  shorter_height_balance removed_le_one)

open scoped Fm

set_option autoImplicit false
set_option maxHeartbeats 230000

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Read the actual retained permutation word at this column's ordinal. -/
def determinantWord (p P j : PTm n) : PTm n := entry (words (heightAt p j)) (entry P j)

/-- Find the prefix column assigned to the restored row. The remainder
keeps this position bounded even before a valid ordinal is supplied. -/
def selectedColumn (p w P j : PTm n) : PTm n :=
  rem (preimage (heightAt p j) (determinantWord p P j) (shorterHeight p w j)) (heightAt p j)

/-- Only a newly restored box contributes to the row exponent. -/
def projectedAtom (p w P j : PTm n) : PTm n :=
  removed p w j * pw (exponentRadix p) (selectedColumn p w P j)

def upperAtom (p w j : PTm n) : PTm n :=
  removed p w j * pw (exponentRadix p) (shorterHeight p w j)

ipra_subst determinantWord [subst_entry, subst_words, subst_heightAt]
ipra_subst selectedColumn [subst_ap2, subst_preimage, subst_heightAt, subst_determinantWord, subst_shorterHeight]
ipra_subst projectedAtom [subst_removed, subst_exponentRadix, subst_selectedColumn]
ipra_subst upperAtom [subst_removed, subst_exponentRadix, subst_shorterHeight]

private theorem restored_height (p w j : PTm n) (chosen : Γ ⊢[PRAAx] removed p w j ≐ one) :
    Γ ⊢[PRAAx] heightAt p j ≐ succ (shorterHeight p w j) := by
  ipra_rw [← shorter_height_balance p w j, chosen, ← succ_eq_add_one]

/-- The matched prefix column is at most the final position. -/
theorem selected_column_le (p w P j : PTm n) (chosen : Γ ⊢[PRAAx] removed p w j ≐ one) :
    Γ ⊢[PRAAx] le (selectedColumn p w P j) (shorterHeight p w j) := by
  have height := restored_height p w j chosen
  have remBound := (div_mod_at (x := preimage (heightAt p j) (determinantWord p P j)
    (shorterHeight p w j)) height).andE₂
  exact Order.le_of_lt_succ (lt_congr (.eqRefl _) height remBound)

/-- For a retained Leibniz word, the selected column is the position
whose digit is the restored final row. -/
theorem selected_column_reads_restored_row (p w P j : PTm n)
    (chosen : Γ ⊢[PRAAx] removed p w j ≐ one)
    (valid : Γ ⊢[PRAAx] lt (entry P j) (count (heightAt p j))) :
    Γ ⊢[PRAAx] digit (heightAt p j) (determinantWord p P j) (selectedColumn p w P j) ≐
      shorterHeight p w j := by
  let h := heightAt p j
  let W := determinantWord p P j
  let s := shorterHeight p w j
  have height : Γ ⊢[PRAAx] h ≐ succ s := restored_height p w j chosen
  have hs : Γ ⊢[PRAAx] lt s h :=
    lt_congr (.eqRefl _) height.eqSymm (Order.lt_succ_of_le (le_refl _))
  have hw := retained_bound h (entry P j) valid
  have hp := (checker_reflection h W).iffMpr (retained_valid h (entry P j) valid)
  have found := preimage_spec h W s hw hp hs
  have same : Γ ⊢[PRAAx] selectedColumn p w P j ≐ preimage h W s :=
    (Division.div_mod_of_lt height found.andE₁).andE₂
  ipra_rw [same]
  exact found.andE₂

theorem projected_atom_le (p w P j : PTm n) :
    Γ ⊢[PRAAx] le (projectedAtom p w P j) (upperAtom p w j) := by
  ipra_rcases zero_or_succ (removed p w j) as h0 | hs
  · unfold projectedAtom upperAtom
    ipra_rw [h0, zero_mul, zero_mul]
    exact le_refl zero
  · have bit : (removed p w j ≐ succ (pred (removed p w j))) :: Γ ⊢[PRAAx] removed p w j ≐ one :=
      le_antisymm (removed_le_one p w j) (by ipra_le! with [hs])
    unfold projectedAtom upperAtom
    exact Common.mul_le_mul (le_refl _) (pw_le_pw_exp (Common.one_le_succ _)
      (selected_column_le p w P j bit))

theorem projected_atom_lt (p w P j : PTm n)
    (chosen : Γ ⊢[PRAAx] removed p w j ≐ one)
    (below : Γ ⊢[PRAAx] lt (selectedColumn p w P j) (shorterHeight p w j)) :
    Γ ⊢[PRAAx] lt (projectedAtom p w P j) (upperAtom p w j) := by
  unfold projectedAtom upperAtom
  ipra_rw [chosen, one_mul, one_mul]
  exact pw_lt_exp (Common.succ_le_succ (Common.succ_le_succ (zero_le (columnCount p)))) below

private def projectData (p w P : PTm n) : PTm n := pairT p (pairT w P)
private def upperData (p w : PTm n) : PTm n := pairT p w

private def projectBody : PTm 2 :=
  projectedAtom (fstT (var 1)) (fstT (sndT (var 1))) (sndT (sndT (var 1))) (var 0)

private def upperBody : PTm 2 := upperAtom (fstT (var 1)) (sndT (var 1)) (var 0)

private theorem project_body_at (p w P j : PTm n) :
    Γ ⊢[PRAAx] inst2 projectBody j (projectData p w P) ≐ projectedAtom p w P j := by
  have tail := snd_pair (Γ := Γ) p (pairT w P)
  ipra_congr (projectedAtom (var 0) (var 1) (var 2) (var 3) : PTm 4)
    with [fst_pair p (pairT w P), tail.fstE, tail.sndE, .eqRefl j]
    using [projectBody, projectData, inst2, subst_projectedAtom]

private theorem upper_body_at (p w j : PTm n) :
    Γ ⊢[PRAAx] inst2 upperBody j (upperData p w) ≐ upperAtom p w j := by
  ipra_congr (upperAtom (var 0) (var 1) (var 2) : PTm 3)
    with [fst_pair p w, snd_pair p w, .eqRefl j]
    using [upperBody, upperData, inst2, subst_upperAtom]

/-- The radix address of the removed-row part of one determinant term. -/
def projectedRowCode (p w P : PTm n) : PTm n :=
  ap2 (sumF projectBody) (columnCount p) (projectData p w P)

/-- The exponent address of the top removed-row choice. -/
def upperRowCode (p w : PTm n) : PTm n :=
  ap2 (sumF upperBody) (columnCount p) (upperData p w)

private def deficitBody : PTm 2 :=
  monus (upperAtom (fstT (var 1)) (fstT (sndT (var 1))) (var 0)) projectBody

private def deficitCode (p w P : PTm n) : PTm n :=
  ap2 (sumF deficitBody) (columnCount p) (projectData p w P)

private theorem deficit_body_at (p w P j : PTm n) :
    Γ ⊢[PRAAx] inst2 deficitBody j (projectData p w P) ≐ monus (upperAtom p w j) (projectedAtom p w P j) := by
  have left : Γ ⊢[PRAAx]
      inst2 (upperAtom (fstT (var 1)) (fstT (sndT (var 1))) (var 0)) j (projectData p w P) ≐
        upperAtom p w j := by
    ipra_congr (upperAtom (var 0) (var 1) (var 2) : PTm 3)
      with [fst_pair p (pairT w P), (snd_pair p (pairT w P)).fstE, .eqRefl j]
      using [projectData, inst2, subst_upperAtom]
  unfold deficitBody
  simpa only [inst2, LeanProofs.IPRA.PTm.subst_monus] using
    congrMonus left (project_body_at p w P j)

private theorem projection_deficit_balance (p w P : PTm n) :
    Γ ⊢[PRAAx] projectedRowCode p w P + deficitCode p w P ≐ upperRowCode p w := by
  ipra_rw [← sum_add projectBody deficitBody (columnCount p) (projectData p w P)]
  apply sum_congr_bounded
  ipra_enter [hi] using [projectData, upperData, subst_pairT, inst2_addBody]
  exact (congrAdd (project_body_at _ _ _ _) (deficit_body_at _ _ _ _)).eqTrans
    (((eq_add_of_le (projected_atom_le _ _ _ _)).eqSymm).eqTrans (upper_body_at _ _ _).eqSymm)

/-- The projected exponent of every compiled Leibniz word is at most
the one putting every restored row at the final prefix position. -/
theorem projected_row_code_le (p w P : PTm n) :
    Γ ⊢[PRAAx] le (projectedRowCode p w P) (upperRowCode p w) :=
  le_congr (.eqRefl _) (projection_deficit_balance p w P) (le_add_right _ _)

/-- One restored box below the final position makes the entire
removed-row exponent strictly smaller. -/
theorem projected_row_code_lt (p w P j : PTm n)
    (hj : Γ ⊢[PRAAx] lt j (columnCount p))
    (chosen : Γ ⊢[PRAAx] removed p w j ≐ one)
    (below : Γ ⊢[PRAAx] lt (selectedColumn p w P j) (shorterHeight p w j)) :
    Γ ⊢[PRAAx] lt (projectedRowCode p w P) (upperRowCode p w) := by
  have one_le := Common.one_le_monus_of_lt _ _ (projected_atom_lt p w P j chosen below)
  have pos : Γ ⊢[PRAAx] le one (deficitCode p w P) :=
    le_trans (le_congr (.eqRefl _) (deficit_body_at p w P j).eqSymm one_le) (sum_term_le deficitBody hj)
  ipra_le! with [pos, projection_deficit_balance p w P]

/-- Every restored box is matched to its final prefix position. -/
def topChoices (p w P : PTm n) : Fm PTm n :=
  .all (lt (var 0) (columnCount (Syn.shift p)) ⟶
    (removed (Syn.shift p) (Syn.shift w) (var 0) ≐ one) ⟶
      selectedColumn (Syn.shift p) (Syn.shift w) (Syn.shift P) (var 0) ≐
        shorterHeight (Syn.shift p) (Syn.shift w) (var 0))

ipra_subst topChoices [Syn.subst_shift, Syn.shift_subst, subst_columnCount, subst_removed,
  subst_selectedColumn, subst_shorterHeight]
ipra_subst projectData
ipra_subst upperData
ipra_subst projectedRowCode [subst_ap2, subst_columnCount, subst_projectData]
ipra_subst upperRowCode [subst_ap2, subst_columnCount, subst_upperData]

private theorem top_choice_at (p w P j : PTm n) (h : Γ ⊢[PRAAx] topChoices p w P)
    (hj : Γ ⊢[PRAAx] lt j (columnCount p)) (bit : Γ ⊢[PRAAx] removed p w j ≐ one) :
    Γ ⊢[PRAAx] selectedColumn p w P j ≐ shorterHeight p w j := by
  ipra_elim h at j with [hj, bit] using
    [topChoices, one, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]

theorem projected_row_code_eq_of_top (p w P : PTm n) (top : Γ ⊢[PRAAx] topChoices p w P) :
    Γ ⊢[PRAAx] projectedRowCode p w P ≐ upperRowCode p w := by
  apply sum_congr_bounded
  ipra_enter [index] with [top] using [subst_topChoices, subst_columnCount, subst_projectData, subst_upperData]
  ipra_rw [project_body_at, upper_body_at]
  let p' := subst (fun i => var i.succ) p
  let w' := subst (fun i => var i.succ) w
  let P' := subst (fun i => var i.succ) P
  ipra_rcases zero_or_succ (removed p' w' (var 0)) as h0 | hs with [top, index]
  · unfold projectedAtom upperAtom
    dsimp only [p', w'] at h0
    ipra_rw [h0, zero_mul, zero_mul]
  · have bit := le_antisymm (removed_le_one p' w' (var 0)) (le_congr (.eqRefl _) hs.eqSymm (Common.one_le_succ _))
    unfold projectedAtom upperAtom
    dsimp only [p', w', P'] at bit
    ipra_rw [top_choice_at _ _ _ _ top index bit]

theorem top_of_projected_row_code_eq (p w P : PTm n)
    (eq : Γ ⊢[PRAAx] projectedRowCode p w P ≐ upperRowCode p w) :
    Γ ⊢[PRAAx] topChoices p w P := by
  ipra_enter [index, bit] with [eq] using [subst_projectedRowCode, subst_upperRowCode]
  let p' := subst (fun i => var i.succ) p
  let w' := subst (fun i => var i.succ) w
  let P' := subst (fun i => var i.succ) P
  ipra_rcases eq_or_ne (selectedColumn p' w' P' (var 0)) (shorterHeight p' w' (var 0))
    as heq | hne with [index, bit, eq]
  · exact heq
  · have strict := projected_row_code_lt p' w' P' (var 0) index bit
      (Order.lt_of_le_of_ne (selected_column_le p' w' P' (var 0) bit) hne)
    dsimp only [p', w', P'] at strict
    ipra_rw [eq] at strict
    exact lt_irrefl _ _ strict

/-- The same projected row code can be summed in reverse column
order. -/
theorem projected_row_code_congr_reflected (f : PTm 2) (p w P x : PTm n)
    (h : Γ ⊢[PRAAx] .all (lt (var 0) (columnCount (Syn.shift p)) ⟶
      inst2 f (var 0) (Syn.shift x) ≐ projectedAtom (Syn.shift p) (Syn.shift w) (Syn.shift P)
        (monus (columnCount (Syn.shift p)) (succ (var 0))))) :
    Γ ⊢[PRAAx] ap2 (sumF f) (columnCount p) x ≐ projectedRowCode p w P := by
  refine (sum_congr_bounded _ _ _ _ _ ?_).eqTrans
    (sum_reflect projectBody (columnCount p) (projectData p w P)).eqSymm
  ipra_enter [hp] using [subst_pairT, subst_projectData, subst_columnCount]
  rw [inst2_rflBody]
  ipra_rw [fst_pair, snd_pair, project_body_at]
  simpa only [Syn.shift, subst_columnCount] using h.allOpen.wk.impE hp

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalBorderingProjectedExponent
