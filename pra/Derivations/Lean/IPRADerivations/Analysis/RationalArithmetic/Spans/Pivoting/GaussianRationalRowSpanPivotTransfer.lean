import IPRADerivations.Analysis.RationalArithmetic.Spans.GaussianRationalRowSpan

/-!
# Actual coefficients transporting a reduced row combination backwards

The pivot coordinate receives the normalized difference between its
old weight and the actual off-pivot weighted column. All other raw
weights are retained. Masked and single-spike sums prove the column
identity for the original elimination program, without a supplied
change-of-basis or combination law.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace LeanProofs.IPRA.Analysis.GaussianRationalRowSpanPivotTransfer

open_ipra
open GaussianRationalHorner (qzero qadd qmul canonical)
open GaussianRationalMetric (qsub qnegative)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr qsub_congr qzero_canonical)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalRowElimination (inverse normalizedPivot eliminate)
open GaussianRationalRowSpan (columnBody columnData combinationAt membership)
open GaussianTranslatedNonconstant (recode recode_eq recode_canonical)
open GaussianRationalFiniteSum (sum sum_canonical)
open GaussianRationalMonicReconstruction (spike spike_hit spike_miss)
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel sel_one sel_zero)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence sequence_length sequence_decode subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length entry_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def maskBody (f : PTm 2) : PTm 2 := sel (eqb (var 0) (fstT (var 1))) qzero
  (inst2 f (var 0) (sndT (var 1)))
def maskSum (f : PTm 2) (R i x : PTm n) : PTm n := sum (maskBody f) R (pairT i x)
def offColumn (A R u i j : PTm n) : PTm n := maskSum columnBody R i (columnData A u j)
def correction (A R u i p : PTm n) : PTm n :=
  qmul (inverse A i p) (qsub (entry u i) (offColumn A R u i p))
def value (A R u i p r : PTm n) : PTm n := sel (eqb r i) (correction A R u i p) (entry u r)
def data (A R u i p : PTm n) : PTm n := pairT A (pairT R (pairT u (pairT i p)))
def fields (q : PTm n) : Fin 5 → PTm n :=
  ![fstT q,fstT (sndT q),fstT (sndT (sndT q)),fstT (sndT (sndT (sndT q))),sndT (sndT (sndT (sndT q)))]
def body : PTm 2 := value (fields (var 1) 0) (fields (var 1) 1) (fields (var 1) 2)
  (fields (var 1) 3) (fields (var 1) 4) (var 0)
def transfer (A R u i p : PTm n) : PTm n := sequence body R (data A R u i p)

ipra_subst maskSum
ipra_subst offColumn
ipra_subst correction
ipra_subst value [sel]
ipra_subst data
@[simp] theorem subst_fields {k : ℕ} (σ : Fin n → PTm k) (q : PTm n) (j : Fin 5) :
    Syn.subst σ (fields q j) = fields (Syn.subst σ q) j :=
  subst_pairVectorField σ 4 q j
ipra_subst transfer

theorem mask_body_at (f : PTm 2) (i r x : PTm n) : Γ ⊢[PRAAx]
    inst2 (maskBody f) r (pairT i x) ≐ sel (eqb r i) qzero (inst2 f r x) := by
  have read : Syn.subst ![r,pairT i x] (Syn.subst ![var 0,sndT (var 1)] f) = inst2 f r (sndT (pairT i x)) := by
    simp only [inst2,Syn.subst_subst]
    congr 1
    funext j
    fin_cases j <;> simp
  simp only [maskBody,inst2,sel,PTm.subst_add,PTm.subst_mul,PTm.subst_monus,subst_eqb,
    GaussianRationalHorner.subst_qzero,subst_fstT,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,read,
    one,ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero]
  exact congrAdd
    (congrMul (AnalyticNumberTheory.Euler.congrEqb (.eqRefl _) (fst_pair _ _)) (.eqRefl _))
    (congrMul (congrMonus (.eqRefl _) (AnalyticNumberTheory.Euler.congrEqb (.eqRefl _) (fst_pair _ _)))
      (congrInst2 f (.eqRefl _) (snd_pair _ _)))

theorem add_zero_recode (q : PTm n) : Γ ⊢[PRAAx] qadd q qzero ≐ recode q :=
  (GaussianRationalSyntheticCoefficientValues.qadd_recode_left q qzero).eqSymm.eqTrans
    (GaussianReciprocalHorner.qadd_zero_right _ (recode_canonical _))

theorem mask_spike (i r q : PTm n) : Γ ⊢[PRAAx]
    qadd (sel (eqb r i) qzero q) (spike i (recode q) r) ≐ recode q := by
  refine .orE (eq_or_ne r i) ?_ ?_
  · exact (qadd_congr (sel_one (eqb_of_eq Prf.hyp0)) (spike_hit _ _ _ Prf.hyp0)).eqTrans
      (GaussianRationalSyntheticDivision.qzero_add _ (recode_canonical _))
  · exact (qadd_congr (sel_zero (eqb_of_ne Prf.hyp0)) (spike_miss _ _ _ Prf.hyp0)).eqTrans (add_zero_recode _)

theorem sum_decompose (f : PTm 2) (R i x : PTm n) (hi : Γ ⊢[PRAAx] lt i R) : Γ ⊢[PRAAx]
    sum f R x ≐ qadd (maskSum f R i x) (recode (inst2 f i x)) := by
  refine (GaussianRationalPermutationSum.sum_recode f R x).eqSymm.eqTrans
    ((GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_).eqSymm.eqTrans
      ((GaussianRationalFiniteSum.sum_add _ _ _ _).eqTrans
        (qadd_congr (.eqRefl _) (GaussianRationalPermutationSum.delta_selected f R i x hi))))
  ipra_enter [_hr] using [GaussianRationalFiniteSum.inst2_addBody, GaussianRationalPermutationSum.inst2_recodeBody]
  exact (qadd_congr (mask_body_at f _ (var 0) _)
    (GaussianRationalPermutationSum.delta_body_at f _ (var 0) _)).eqTrans
      (mask_spike _ (var 0) _)

theorem fields_at (A R u i p : PTm n) (j : Fin 5) : Γ ⊢[PRAAx]
    fields (data A R u i p) j ≐ ![A,R,u,i,p] j :=
  pairVectorField_eq 4 ![A,R,u,i,p] (.eqRefl _) j
theorem body_at (A R u i p r : PTm n) : Γ ⊢[PRAAx]
    inst2 body r (data A R u i p) ≐ value A R u i p r := by
  simp only [body,inst2,subst_value,subst_fields,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_congr (value (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) : PTm 6) with
    [fields_at A R u i p 0,fields_at A R u i p 1,fields_at A R u i p 2,
     fields_at A R u i p 3,fields_at A R u i p 4,.eqRefl r]
    using [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.cons_val_four]
theorem transfer_length (A R u i p : PTm n) : Γ ⊢[PRAAx] length (transfer A R u i p) ≐ R := sequence_length _ _ _
theorem transfer_lookup (A R u i p r : PTm n) (hr : Γ ⊢[PRAAx] lt r R) : Γ ⊢[PRAAx]
    entry (transfer A R u i p) r ≐ value A R u i p r :=
  (sequence_decode body (x := data A R u i p) hr).eqTrans (body_at _ _ _ _ _ _)
theorem transfer_pivot (A R u i p : PTm n) (hi : Γ ⊢[PRAAx] lt i R) : Γ ⊢[PRAAx]
    entry (transfer A R u i p) i ≐ correction A R u i p :=
  (transfer_lookup _ _ _ _ _ _ hi).eqTrans (sel_one (eqb_of_eq (.eqRefl _)))
theorem transfer_other (A R u i p r : PTm n) (hr : Γ ⊢[PRAAx] lt r R) (hne : Γ ⊢[PRAAx] neg (r ≐ i)) : Γ ⊢[PRAAx]
    entry (transfer A R u i p) r ≐ entry u r :=
  (transfer_lookup _ _ _ _ _ _ hr).eqTrans (sel_zero (eqb_of_ne hne))

theorem weighted_elimination (u a b z : PTm n) : Γ ⊢[PRAAx]
    qmul u (qsub a (qmul b z)) ≐ qadd (qmul u a) (qmul (qnegative z) (qmul u b)) := by
  have negative : Γ ⊢[PRAAx] qnegative (qmul b z) ≐ qmul (qnegative z) b :=
    (GaussianInverseBinomialRows.negative_congr (GaussianRationalPowerAlgebra.qmul_commutative b z)).eqTrans
      (GaussianInverseBinomialRows.negative_product z b)
  have product : Γ ⊢[PRAAx] qmul u (qnegative (qmul b z)) ≐ qmul (qnegative z) (qmul u b) :=
    (qmul_congr (.eqRefl _) negative).eqTrans
      ((GaussianReciprocalHorner.qmul_associative _ _ _).eqSymm.eqTrans
        ((qmul_congr (GaussianRationalPowerAlgebra.qmul_commutative _ _) (.eqRefl _)).eqTrans
          (GaussianReciprocalHorner.qmul_associative _ _ _)))
  exact (GaussianRationalCoefficientScaling.qmul_add _ _ _).eqTrans (qadd_congr (.eqRefl _) product)

theorem off_reduced (A R N u i p j : PTm n) (hj : Γ ⊢[PRAAx] lt j N) : Γ ⊢[PRAAx]
    offColumn (eliminate A R N i p) R u i j ≐ qadd (offColumn A R u i j)
      (qmul (qnegative (normalizedPivot A i p j)) (offColumn A R u i p)) := by
  apply GaussianInverseBinomialRows.linear_sum (maskBody columnBody) (maskBody columnBody) (maskBody columnBody) R
    (pairT i (columnData (eliminate A R N i p) u j)) (pairT i (columnData A u j))
    (pairT i (columnData A u p)) (qnegative (normalizedPivot A i p j))
  ipra_enter [hr] with [hj]
  refine .orE (eq_or_ne (var 0) (Syn.shift i)) ?_ ?_
  · exact ((mask_body_at columnBody _ (var 0) _).eqTrans (sel_one (eqb_of_eq Prf.hyp0))).eqTrans
      (((qadd_congr ((mask_body_at columnBody _ (var 0) _).eqTrans (sel_one (eqb_of_eq Prf.hyp0)))
        ((qmul_congr (.eqRefl _) ((mask_body_at columnBody _ (var 0) _).eqTrans (sel_one (eqb_of_eq Prf.hyp0)))).eqTrans
          (GaussianRationalSyntheticDivision.qmul_zero_right _))).eqTrans
        (GaussianRationalSyntheticDivision.qzero_add _ qzero_canonical)).eqSymm)
  · exact ((mask_body_at columnBody _ (var 0) _).eqTrans ((sel_zero (eqb_of_ne Prf.hyp0)).eqTrans
      ((GaussianRationalRowSpan.column_body_at _ _ _ _).eqTrans
        ((qmul_congr (.eqRefl _) (GaussianRationalRowElimination.eliminated_lookup _ _ _ _ _ _ _
          hr.wk hj.wk Prf.hyp0)).eqTrans (weighted_elimination _ _ _ _))))).eqTrans
      ((qadd_congr
        ((mask_body_at columnBody _ (var 0) _).eqTrans ((sel_zero (eqb_of_ne Prf.hyp0)).eqTrans (GaussianRationalRowSpan.column_body_at _ _ _ _)))
        (qmul_congr (.eqRefl _) ((mask_body_at columnBody _ (var 0) _).eqTrans ((sel_zero (eqb_of_ne Prf.hyp0)).eqTrans
          (GaussianRationalRowSpan.column_body_at _ _ _ _))))).eqSymm)

theorem negative_cross (a b : PTm n) : Γ ⊢[PRAAx] qmul (qnegative a) b ≐ qmul (qnegative b) a :=
  (GaussianInverseBinomialRows.negative_product a b).eqSymm.eqTrans
    ((GaussianInverseBinomialRows.negative_congr (GaussianRationalPowerAlgebra.qmul_commutative a b)).eqTrans
      (GaussianInverseBinomialRows.negative_product b a))

theorem collect_correction (a b s z : PTm n) : Γ ⊢[PRAAx]
    qadd (qadd a (qmul (qnegative z) s)) (qmul b z) ≐ qadd a (qmul (qsub b s) z) :=
  (GaussianRationalSumAlgebra.qadd_associative _ _ _).eqTrans
    (qadd_congr (.eqRefl a) ((GaussianReciprocalHorner.qadd_commutative _ _).eqTrans
      ((qadd_congr (.eqRefl _) (negative_cross z s)).eqTrans
        (GaussianRationalRowElimination.distribute_right b (qnegative s) z).eqSymm)))

theorem reduced_combination (A R N u i p j : PTm n) (hi : Γ ⊢[PRAAx] lt i R)
    (hj : Γ ⊢[PRAAx] lt j N) : Γ ⊢[PRAAx]
    combinationAt (eliminate A R N i p) R u j ≐ qadd (offColumn A R u i j)
      (qmul (qsub (entry u i) (offColumn A R u i p)) (normalizedPivot A i p j)) := by
  have e : Γ ⊢[PRAAx] recode (inst2 columnBody i (columnData (eliminate A R N i p) u j)) ≐
      qmul (entry u i) (normalizedPivot A i p j) :=
    (GaussianTranslatedNonconstant.recode_congr (GaussianRationalRowSpan.column_body_at _ _ _ _)).eqTrans
      ((recode_eq _ (GaussianRationalHorner.qmul_canonical _ _)).eqTrans
        (qmul_congr (.eqRefl _) (GaussianRationalRowElimination.normalized_lookup _ _ _ _ _ _ hi hj)))
  exact (sum_decompose columnBody R i (columnData (eliminate A R N i p) u j) hi).eqTrans
    ((qadd_congr (off_reduced A R N u i p j hj) e).eqTrans (collect_correction _ _ _ _))

theorem off_column_eq_of_other (A R u v i j : PTm n)
    (hother : (neg (var 0 ≐ Syn.shift i) :: lt (var 0) (Syn.shift R) :: Γ.map Fm.shift) ⊢[PRAAx]
      entry (Syn.shift v) (var 0) ≐ entry (Syn.shift u) (var 0)) :
    Γ ⊢[PRAAx] offColumn A R v i j ≐ offColumn A R u i j := by
  apply GaussianRationalFiniteSum.sum_congr_bounded
  ipra_enter [_hr]
  refine .orE (eq_or_ne (var 0) (Syn.shift i)) ?_ ?_
  · exact ((mask_body_at columnBody _ (var 0) _).eqTrans (sel_one (eqb_of_eq Prf.hyp0))).eqTrans
      ((mask_body_at columnBody _ (var 0) _).eqTrans (sel_one (eqb_of_eq Prf.hyp0))).eqSymm
  · exact ((mask_body_at columnBody _ (var 0) _).eqTrans ((sel_zero (eqb_of_ne Prf.hyp0)).eqTrans
      ((GaussianRationalRowSpan.column_body_at _ _ _ (var 0)).eqTrans
        (qmul_congr hother (.eqRefl _))))).eqTrans
      ((mask_body_at columnBody _ (var 0) _).eqTrans ((sel_zero (eqb_of_ne Prf.hyp0)).eqTrans
        (GaussianRationalRowSpan.column_body_at _ _ _ (var 0)))).eqSymm

theorem off_transfer (A R u i p j : PTm n) : Γ ⊢[PRAAx]
    offColumn A R (transfer A R u i p) i j ≐ offColumn A R u i j :=
  off_column_eq_of_other A R u (transfer A R u i p) i j (by
    simp only [Syn.shift,subst_transfer]
    exact transfer_other _ _ _ _ _ _ Prf.hyp1 Prf.hyp0)

theorem correction_product (A R u i p j : PTm n) : Γ ⊢[PRAAx]
    qmul (correction A R u i p) (cell A i j) ≐
      qmul (qsub (entry u i) (offColumn A R u i p)) (normalizedPivot A i p j) :=
  (qmul_congr (GaussianRationalPowerAlgebra.qmul_commutative _ _) (.eqRefl _)).eqTrans
    (GaussianReciprocalHorner.qmul_associative _ _ _)

theorem transferred_combination (A R u i p j : PTm n) (hi : Γ ⊢[PRAAx] lt i R) : Γ ⊢[PRAAx]
    combinationAt A R (transfer A R u i p) j ≐ qadd (offColumn A R u i j)
      (qmul (qsub (entry u i) (offColumn A R u i p)) (normalizedPivot A i p j)) := by
  have e : Γ ⊢[PRAAx] recode (inst2 columnBody i (columnData A (transfer A R u i p) j)) ≐
      qmul (qsub (entry u i) (offColumn A R u i p)) (normalizedPivot A i p j) :=
    (GaussianTranslatedNonconstant.recode_congr (GaussianRationalRowSpan.column_body_at _ _ _ _)).eqTrans
      ((recode_eq _ (GaussianRationalHorner.qmul_canonical _ _)).eqTrans
        ((qmul_congr (transfer_pivot A R u i p hi) (.eqRefl _)).eqTrans (correction_product A R u i p j)))
  exact (sum_decompose columnBody R i (columnData A (transfer A R u i p) j) hi).eqTrans
    (qadd_congr (off_transfer A R u i p j) e)

theorem column_transfer (A R N u i p j : PTm n) (hi : Γ ⊢[PRAAx] lt i R) (hj : Γ ⊢[PRAAx] lt j N) : Γ ⊢[PRAAx]
    combinationAt (eliminate A R N i p) R u j ≐ combinationAt A R (transfer A R u i p) j :=
  (reduced_combination A R N u i p j hi hj).eqTrans (transferred_combination A R u i p j hi).eqSymm

theorem column_backward (A R N u i p j : PTm n) (hi : Γ ⊢[PRAAx] lt i R) (hj : Γ ⊢[PRAAx] lt j N) : Γ ⊢[PRAAx]
    combinationAt A R (transfer A R u i p) j ≐ combinationAt (eliminate A R N i p) R u j :=
  (column_transfer A R N u i p j hi hj).eqSymm

theorem combination_entry_transfer (A R N u i p j : PTm n) (hi : Γ ⊢[PRAAx] lt i R)
    (hj : Γ ⊢[PRAAx] lt j N) : Γ ⊢[PRAAx]
    entry (GaussianRationalRowSpan.rowCombination (eliminate A R N i p) R N u) j ≐
      entry (GaussianRationalRowSpan.rowCombination A R N (transfer A R u i p)) j :=
  (GaussianRationalRowSpan.combination_lookup _ _ _ _ _ hj).eqTrans
    ((column_transfer A R N u i p j hi hj).eqTrans (GaussianRationalRowSpan.combination_lookup _ _ _ _ _ hj).eqSymm)

theorem membership_of_column (A₁ A₂ R N u₁ u₂ v : PTm n)
    (hm : Γ ⊢[PRAAx] membership A₁ R N u₁ v)
    (hcol : (lt (var 0) (Syn.shift N) :: Γ.map Fm.shift) ⊢[PRAAx]
      combinationAt (Syn.shift A₁) (Syn.shift R) (Syn.shift u₁) (var 0) ≐
        combinationAt (Syn.shift A₂) (Syn.shift R) (Syn.shift u₂) (var 0)) :
    Γ ⊢[PRAAx] membership A₂ R N u₂ v := by
  ipra_enter [hj] with [hm]
  exact GaussianRationalValueEquality.value_equal_trans _ _ _
    (GaussianRationalRowSpan.membership_at _ _ _ _ _ (var 0) hm hj)
    (GaussianRationalValueEquality.value_equal_of_code
      ((GaussianRationalRowSpan.combination_lookup _ _ _ _ (var 0) hj).eqTrans
        (hcol.eqTrans (GaussianRationalRowSpan.combination_lookup _ _ _ _ (var 0) hj).eqSymm)))

theorem membership_backward (A R N u i p v : PTm n)
    (hInput : Γ ⊢[PRAAx] GaussianRationalRowElimination.input A R N i p)
    (hm : Γ ⊢[PRAAx] membership (eliminate A R N i p) R N u v) : Γ ⊢[PRAAx]
    membership A R N (transfer A R u i p) v := by
  ipra_enter [hj] with [hInput, hm]
  exact GaussianRationalValueEquality.value_equal_trans _ _ _
    (GaussianRationalRowSpan.membership_at _ _ _ _ _ (var 0) hm hj)
    (GaussianRationalValueEquality.value_equal_of_code
      ((GaussianRationalRowSpan.combination_lookup _ _ _ _ (var 0) hj).eqTrans
        ((column_transfer _ _ _ _ _ _ (var 0) (.andE₁ (.andE₂ hInput)) hj).eqTrans
          (GaussianRationalRowSpan.combination_lookup _ _ _ _ (var 0) hj).eqSymm)))

def outputF : PR 5 := PTm.toPR (transfer (var 0) (var 1) (var 2) (var 3) (var 4))
def run (A R u i p : PTm n) : PTm n := app outputF ![A,R,u,i,p]
ipra_subst run
theorem program_at (A R u i p : PTm n) : Γ ⊢[PRAAx] run A R u i p ≐ transfer A R u i p := by
  simpa [run,outputF] using toPR_eq (Γ := Γ) (transfer (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5) ![A,R,u,i,p]
theorem returned_length (A R u i p : PTm n) : Γ ⊢[PRAAx] length (run A R u i p) ≐ R :=
  (congrFst (program_at A R u i p)).eqTrans (transfer_length A R u i p)
theorem returned_pivot (A R u i p : PTm n) (hi : Γ ⊢[PRAAx] lt i R) : Γ ⊢[PRAAx]
    entry (run A R u i p) i ≐ correction A R u i p :=
  (entry_congr (program_at A R u i p) (.eqRefl _)).eqTrans (transfer_pivot A R u i p hi)
theorem returned_other (A R u i p r : PTm n) (hr : Γ ⊢[PRAAx] lt r R) (hne : Γ ⊢[PRAAx] neg (r ≐ i)) : Γ ⊢[PRAAx]
    entry (run A R u i p) r ≐ entry u r :=
  (entry_congr (program_at A R u i p) (.eqRefl _)).eqTrans (transfer_other A R u i p r hr hne)
theorem returned_column_backward (A R N u i p j : PTm n) (hi : Γ ⊢[PRAAx] lt i R)
    (hj : Γ ⊢[PRAAx] lt j N) : Γ ⊢[PRAAx]
    combinationAt A R (run A R u i p) j ≐ combinationAt (eliminate A R N i p) R u j :=
  (GaussianRationalFiniteSum.sum_index_congr columnBody (.eqRefl R)
    (congrPairT (.eqRefl A) (congrPairT (program_at A R u i p) (.eqRefl j)))).eqTrans
      (column_backward A R N u i p j hi hj)

theorem actual_transfer_length_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 5
    (length (transfer (var 0) (var 1) (var 2) (var 3) (var 4)) ≐ var 1) := closeUniv 5 (transfer_length _ _ _ _ _)
theorem actual_pivot_weight_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 5
    (lt (var 3) (var 1) ⟶ entry (transfer (var 0) (var 1) (var 2) (var 3) (var 4)) (var 3) ≐
      correction (var 0) (var 1) (var 2) (var 3) (var 4)) := closeUniv 5 (.impI (transfer_pivot _ _ _ _ _ Prf.hyp0))
theorem actual_other_weight_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 6
    (lt (var 5) (var 1) ⟶ neg (var 5 ≐ var 3) ⟶
      entry (transfer (var 0) (var 1) (var 2) (var 3) (var 4)) (var 5) ≐ entry (var 2) (var 5)) :=
  closeUniv 6 (.impI (.impI (transfer_other _ _ _ _ _ _ Prf.hyp1 Prf.hyp0)))
theorem actual_column_backward_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 7
    (lt (var 4) (var 1) ⟶ lt (var 6) (var 2) ⟶
      combinationAt (var 0) (var 1) (transfer (var 0) (var 1) (var 3) (var 4) (var 5)) (var 6) ≐
        combinationAt (eliminate (var 0) (var 1) (var 2) (var 4) (var 5)) (var 1) (var 3) (var 6)) :=
  closeUniv 7 (.impI (.impI (column_backward _ _ _ _ _ _ _ Prf.hyp1 Prf.hyp0)))
theorem actual_membership_backward_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 7
    (GaussianRationalRowElimination.input (var 0) (var 1) (var 2) (var 4) (var 5) ⟶
      membership (eliminate (var 0) (var 1) (var 2) (var 4) (var 5)) (var 1) (var 2) (var 3) (var 6) ⟶
        membership (var 0) (var 1) (var 2) (transfer (var 0) (var 1) (var 3) (var 4) (var 5)) (var 6)) :=
  closeUniv 7 (.impI (.impI (membership_backward _ _ _ _ _ _ _ Prf.hyp1 Prf.hyp0)))
theorem actual_program_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 5
    (run (var 0) (var 1) (var 2) (var 3) (var 4) ≐ transfer (var 0) (var 1) (var 2) (var 3) (var 4)) :=
  closeUniv 5 (program_at _ _ _ _ _)
theorem actual_returned_column_backward_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 7
    (lt (var 4) (var 1) ⟶ lt (var 6) (var 2) ⟶
      combinationAt (var 0) (var 1) (run (var 0) (var 1) (var 3) (var 4) (var 5)) (var 6) ≐
        combinationAt (eliminate (var 0) (var 1) (var 2) (var 4) (var 5)) (var 1) (var 3) (var 6)) :=
  closeUniv 7 (.impI (.impI (returned_column_backward _ _ _ _ _ _ _ Prf.hyp1 Prf.hyp0)))

end LeanProofs.IPRA.Analysis.GaussianRationalRowSpanPivotTransfer
