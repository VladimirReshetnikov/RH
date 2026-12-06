import IPRADerivations.Core.Fubini
import IPRADerivations.Core.ProdLemmas
import IPRADerivations.Core.SumOrder
import IPRADerivations.DiophantineNumberTheory.Coprime
import IPRADerivations.Core.BinderTactics

/-!
# Common row-total scaling for a finite natural matrix

Multiply each row by the quotient of the product of all positive row
totals by its own total. Every scaled row has the same total. The exact
column product identity clears the row denominators without division.
-/

namespace LeanProofs.IPRA.Foundations.FiniteRowNormalization

open_ipra exports
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_of_eq' eq_of_dvd')

set_option autoImplicit false

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The original total of row `j` across `m` columns. -/
def rowTotal (a : PTm 3) (m j x : PTm n) : PTm n :=
  ap2 (sumF (rowB a)) m (pairT j x)

/-- The product of the original totals across `d` rows. -/
def totalProduct (a : PTm 3) (d m x : PTm n) : PTm n :=
  ap2 (prodF (oB a)) d (pairT m x)

/-- The original row totals are positive below the number of rows. -/
def rowTotalsPositive (a : PTm 3) (d m x : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift d) ⟶ le one (rowTotal a (Syn.shift m) (var 0) (Syn.shift x)))

/-- The natural product of the entries in a fixed column. -/
def columnProduct (a : PTm 3) (d i x : PTm n) : PTm n :=
  ap2 (prodF (colB a)) d (pairT i x)

/-- The actual common-total scaling of one entry. -/
def scaledEntry (a : PTm 3) (d m j i x : PTm n) : PTm n :=
  inst3 a j i x * quo (totalProduct a d m x) (rowTotal a m j x)

/-- Persistent input to the scaled matrix, retaining both dimensions. -/
def scaledData (d m x : PTm n) : PTm n := pairT d (pairT m x)

/-- Actual scaled matrix body in row-column order. -/
def scaledBody (a : PTm 3) : PTm 3 :=
  scaledEntry a (fstT (var 2)) (fstT (sndT (var 2))) (var 0) (var 1) (sndT (sndT (var 2)))

ipra_subst rowTotal
ipra_subst totalProduct
ipra_subst rowTotalsPositive [subst_rowTotal, Syn.subst_shift, Syn.shift_subst]
ipra_subst columnProduct
ipra_subst scaledEntry [subst_inst3, subst_ap2, subst_totalProduct, subst_rowTotal, PTm.subst_mul]
ipra_subst scaledData

theorem scaled_entry_at (a : PTm 3) (d m j i x : PTm n) :
    Γ ⊢[PRAAx] inst3 (scaledBody a) j i (scaledData d m x) ≐ scaledEntry a d m j i x := by
  show Γ ⊢[PRAAx] Syn.subst ![j, i, scaledData d m x] (scaledBody a) ≐ _
  simp only [scaledBody, subst_scaledEntry, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  let y := scaledData d m x
  have tail : Γ ⊢[PRAAx] sndT y ≐ pairT m x := snd_pair _ _
  have mRead := (congrFst tail).eqTrans (fst_pair m x)
  have xRead := (congrSnd tail).eqTrans (snd_pair m x)
  unfold scaledEntry rowTotal totalProduct
  exact congrMul (congrInst3 a (.eqRefl j) (.eqRefl i) xRead)
    (congrAp2 quoF (congrAp2 _ (fst_pair d (pairT m x)) (congrPairT mRead xRead))
      (congrAp2 _ mRead (congrPairT (.eqRefl j) xRead)))

theorem row_total_positive_at (a : PTm 3) {d m j x : PTm n}
    (h : Γ ⊢[PRAAx] rowTotalsPositive a d m x) (hj : Γ ⊢[PRAAx] lt j d) :
    Γ ⊢[PRAAx] le one (rowTotal a m j x) := by
  ipra_elim h at j with [hj] using [rowTotalsPositive]

theorem total_product_positive (a : PTm 3) (d m x : PTm n)
    (h : Γ ⊢[PRAAx] rowTotalsPositive a d m x) : Γ ⊢[PRAAx] le one (totalProduct a d m x) := by
  refine prod_one_le_bounded (oB a) (pairT m x) d ?_
  ipra_enter [hj] with [h]
  exact le_congr (.eqRefl _) (oB_at a _ _ _).eqSymm (row_total_positive_at a h hj)

/-- The quotient by a positive original row total is exact. -/
theorem row_total_mul_quotient (a : PTm 3) {d m j x : PTm n}
    (hj : Γ ⊢[PRAAx] lt j d) (hp : Γ ⊢[PRAAx] le one (rowTotal a m j x)) :
    Γ ⊢[PRAAx] rowTotal a m j x * quo (totalProduct a d m x) (rowTotal a m j x) ≐ totalProduct a d m x := by
  let f := oB a
  let y := pairT m x
  let suffix := monus d (succ j)
  let cof := ap2 (prodF f) j y * ap2 (prodF (offB f)) suffix (pairT (succ j) y)
  have width : Γ ⊢[PRAAx] d ≐ succ j + suffix := eq_add_of_le hj
  have split : Γ ⊢[PRAAx] totalProduct a d m x ≐ rowTotal a m j x * cof :=
    (congrAp2 (prodF f) width (.eqRefl y)).eqTrans
      ((prod_split_at f (succ j) suffix y).eqTrans
        ((congrMul ((prod_succ f j y).eqTrans
          (congrMul (.eqRefl _) (oB_at a j m x))) (.eqRefl _)).eqTrans (by
            unfold cof rowTotal
            ipra_ring)))
  have pos := Common.pos_of_one_le hp
  exact (eq_of_dvd' pos (dvd_of_eq' pos split)).eqSymm

private theorem row_body_at (a : PTm 3) (j i x : PTm n) :
    Γ ⊢[PRAAx] inst2 (rowB a) i (pairT j x) ≐ inst3 a j i x := by
  rw [inst2_rowB]
  exact congrInst3 a (fst_pair j x) (.eqRefl _) (snd_pair j x)

private theorem column_body_at (a : PTm 3) (j i x : PTm n) :
    Γ ⊢[PRAAx] inst2 (colB a) j (pairT i x) ≐ inst3 a j i x := by
  rw [inst2_colB]
  exact congrInst3 a (.eqRefl _) (fst_pair i x) (snd_pair i x)

/-- Every scaled row has the common total. -/
theorem scaled_row_sum (a : PTm 3) {d m j x : PTm n}
    (h : Γ ⊢[PRAAx] rowTotalsPositive a d m x) (hj : Γ ⊢[PRAAx] lt j d) :
    Γ ⊢[PRAAx] rowTotal (scaledBody a) m j (scaledData d m x) ≐ totalProduct a d m x := by
  have sum : Γ ⊢[PRAAx] rowTotal (scaledBody a) m j (scaledData d m x) ≐
      quo (totalProduct a d m x) (rowTotal a m j x) * rowTotal a m j x := by
    refine sum_scale_bounded (rowB (scaledBody a)) (rowB a) m _ (pairT j x) (pairT j (scaledData d m x)) ?_
    ipra_enter [hi]
    exact (row_body_at _ _ _ _).eqTrans ((scaled_entry_at a _ _ _ _ _).eqTrans
      ((mul_comm _ _).eqTrans (congrMul (.eqRefl _) (row_body_at a _ _ _).eqSymm)))
  exact sum.eqTrans ((mul_comm _ _).eqTrans (row_total_mul_quotient a hj (row_total_positive_at a h hj)))

private def pairedMulBody (f g : PTm 2) : PTm 2 := PairedSum.fstB f * PairedSum.sndB g

private theorem paired_mul_at (f g : PTm 2) (j x y : PTm n) :
    Γ ⊢[PRAAx] inst2 (pairedMulBody f g) j (pairT x y) ≐ inst2 f j x * inst2 g j y := by
  simp only [pairedMulBody, inst2, PTm.subst_mul]
  change Γ ⊢[PRAAx] inst2 (PairedSum.fstB f) j (pairT x y) *
      inst2 (PairedSum.sndB g) j (pairT x y) ≐ _
  rw [PairedSum.inst2_fstB, PairedSum.inst2_sndB]
  exact congrMul (congrInst2 f (.eqRefl _) (fst_pair x y))
    (congrInst2 g (.eqRefl _) (snd_pair x y))

private theorem paired_prod (f g : PTm 2) (d x y : PTm n) :
    Γ ⊢[PRAAx] ap2 (prodF (pairedMulBody f g)) d (pairT x y) ≐
      ap2 (prodF f) d x * ap2 (prodF g) d y := by
  refine (prod_mul_body (PairedSum.fstB f) (PairedSum.sndB g) d (pairT x y)).eqTrans (congrMul ?_ ?_)
  · refine prod_congr_bounded _ _ _ _ _ ?_
    ipra_enter [hi]
    rw [PairedSum.inst2_fstB]
    exact congrInst2 f (.eqRefl _) (fst_pair _ _)
  · refine prod_congr_bounded _ _ _ _ _ ?_
    ipra_enter [hi]
    rw [PairedSum.inst2_sndB]
    exact congrInst2 g (.eqRefl _) (snd_pair _ _)

/-- Clearing the denominators along a column gives the exact common-scale power. -/
theorem scaled_column_product (a : PTm 3) (d m i x : PTm n)
    (h : Γ ⊢[PRAAx] rowTotalsPositive a d m x) :
    Γ ⊢[PRAAx] totalProduct a d m x * columnProduct (scaledBody a) d i (scaledData d m x) ≐
      pw (totalProduct a d m x) d * columnProduct a d i x := by
  refine (paired_prod (oB a) (colB (scaledBody a)) d (pairT m x) (pairT i (scaledData d m x))).eqSymm.eqTrans ?_
  refine (prod_congr_bounded (pairedMulBody (oB a) (colB (scaledBody a)))
    (pairedMulBody (var 1) (colB a)) _ _ d ?_).eqTrans
    (paired_prod (var 1) (colB a) d (totalProduct a d m x) (pairT i x))
  ipra_enter [hj] with [h]
  refine ((paired_mul_at (oB a) (colB (scaledBody a)) _ _ _).eqTrans
    (congrMul (oB_at a _ _ _) ((column_body_at (scaledBody a) _ _ _).eqTrans (scaled_entry_at a _ _ _ _ _)))).eqTrans
    ((Prf.eqTrans (by unfold scaledEntry rowTotal; ipra_ring)
      (congrMul (row_total_mul_quotient a hj (row_total_positive_at a h hj)) (.eqRefl _))).eqTrans
      ((paired_mul_at (var 1) (colB a) _ _ _).eqTrans
        (congrMul (by simp [inst2]; exact .eqRefl _) (column_body_at a _ _ _))).eqSymm)

/-- The total over scaled columns is the number of rows times their common total. -/
theorem scaled_total_column_sum (a : PTm 3) (d m x : PTm n)
    (h : Γ ⊢[PRAAx] rowTotalsPositive a d m x) :
    Γ ⊢[PRAAx] ap2 (sumF (pB (scaledBody a))) m (pairT d (scaledData d m x)) ≐
      d * totalProduct a d m x := by
  refine (fubini (scaledBody a) d m (scaledData d m x)).eqSymm.eqTrans
    ((sum_congr_bounded (oB (scaledBody a)) (var 1) _ _ d ?_).eqTrans (sum_const_param d _))
  ipra_enter [hj] with [h]
  simpa [inst2] using (oB_at (scaledBody a) _ _ _).eqTrans (scaled_row_sum a h hj)

end LeanProofs.IPRA.Foundations.FiniteRowNormalization
