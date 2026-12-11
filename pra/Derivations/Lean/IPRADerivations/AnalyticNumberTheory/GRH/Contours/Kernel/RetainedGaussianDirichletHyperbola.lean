import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.GaussianRationalMultiplesRange
import IPRADerivations.Core.Reindex
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.GaussianRationalZeroTail
import IPRADerivations.Analysis.Polynomials.RootFinding.DominantTerms.DirectionSelection.GaussianDominantPairAlgebra
import IPRADerivations.Core.BinderTactics
import IPRADerivations.Core.LogicTactics

/-! A rectangular sum of Gaussian Dirichlet divisor rows is the finite
hyperbolic sum of positive factor pairs with product at most the cutoff. -/

set_option autoImplicit false
set_option maxHeartbeats 550000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedGaussianDirichletHyperbola

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_le')
open GaussianRationalHorner (qmul qzero subst_qmul)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr qmul_zero_left qzero_canonical qzero_add)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianDominantPairAlgebra (radiusPoint subst_radiusPoint radius_one radius_represents)
open GaussianReciprocalHorner (qmul_one_right)
open LeanProofs.IPRA (shiftBody inst2_shiftBody)
open GaussianRationalFiniteSum (sum multiplyBody multiply_body_at sum_multiply sum_shift_first sum_canonical termsEqual)
open GaussianRationalFubini (row rowBody rowFirst rowSumBody column row_entry row_sum_at column_entry
  column_sum_at fubini)
open GaussianRationalMultiplesRange (multiplesBody multiples_body_at maskedBody masked_at_multiple
  masked_at_nonmultiple sum_positive_multiples)
open RetainedGaussianZeroTail (zeroTail sum_without_zero_tail)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The cell at positive dividend m and positive divisor d. -/
def cell (a b : PTm 2) (m d x : PTm n) : PTm n :=
  qmul (radiusPoint (eqb (rem m d) zero) one) (qmul (inst2 a d x) (inst2 b (quo m d) x))

ipra_subst cell [subst_radiusPoint,subst_inst2,subst_ap2,subst_eqb,one,
  ConciseIPRA.PTm.subst_zero,ConciseIPRA.PTm.subst_succ]

def cellBody (a b : PTm 2) : PTm 3 := cell a b (succ (var 0)) (succ (var 1)) (var 2)

theorem cell_body_at (a b : PTm 2) (i j x : PTm n) :
    inst3 (cellBody a b) i j x = cell a b (succ i) (succ j) x := by
  simp [cellBody,inst3,subst_cell]

private theorem cell_at_multiple (a b : PTm 2) (m d x : PTm n)
    (hm : Γ ⊢[PRAAx] dvd d m) :
    Γ ⊢[PRAAx] cell a b m d x ≐ qmul (inst2 a d x) (inst2 b (quo m d) x) := by
  have e := GaussianDominantPairAlgebra.radius_congr (eqb_of_eq hm) (.eqRefl one)
  let P := qmul (inst2 a d x) (inst2 b (quo m d) x)
  exact (qmul_congr (e.eqTrans radius_one) (.eqRefl P)).eqTrans
    ((qmul_commutative _ P).eqTrans (qmul_one_right P (GaussianRationalHorner.qmul_canonical _ _)))

private theorem cell_at_nonmultiple (a b : PTm 2) (m d x : PTm n)
    (hm : Γ ⊢[PRAAx] neg (dvd d m)) :
    Γ ⊢[PRAAx] cell a b m d x ≐ qzero := by
  have zeroValue : Γ ⊢[PRAAx] radiusPoint (zero : PTm n) one ≐ qzero :=
    GaussianRationalHorner.canonical_unique _ _ _ one
      (GaussianRationalHorner.ofGaussian_canonical _ _ (le_refl _))
      GaussianRationalSyntheticDivision.qzero_canonical (le_refl _)
      (radius_represents zero one (le_refl _)) (GaussianRationalHorner.zero_represents one)
  exact (qmul_congr ((GaussianDominantPairAlgebra.radius_congr (eqb_of_ne hm) (.eqRefl one)).eqTrans zeroValue)
    (.eqRefl _)).eqTrans (qmul_zero_left _)

private def columnProduct (a b : PTm 2) : PTm 2 :=
  qmul (inst2 a (fstT (var 1)) (sndT (var 1)))
    (inst2 b (quo (var 0) (fstT (var 1))) (sndT (var 1)))

private theorem column_product_at (a b : PTm 2) (m d x : PTm n) :
    Γ ⊢[PRAAx] inst2 (columnProduct a b) m (pairT d x) ≐
      qmul (inst2 a d x) (inst2 b (quo m d) x) := by
  simp only [columnProduct,inst2,subst_qmul,subst_reindex2,subst_ap2,subst_fstT,subst_sndT,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  exact qmul_congr (congrInst2 a (fst_pair d x) (snd_pair d x))
    (congrInst2 b (congrAp2 quoF (.eqRefl m) (fst_pair d x)) (snd_pair d x))

private theorem column_mask (a b : PTm 2) (j X x : PTm n) :
    Γ ⊢[PRAAx] column (cellBody a b) j X x ≐
      sum (maskedBody (columnProduct a b)) X (GaussianRationalMultiplesRange.data (succ j) X (pairT (succ j) x)) := by
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hi] using [subst_pairT, GaussianRationalMultiplesRange.subst_data, ConciseIPRA.PTm.subst_succ]
  rw [← GaussianRationalFubini.column_body_at]
  refine (column_entry _ _ _ _).eqTrans ?_
  rw [cell_body_at]
  ipra_rcases eq_or_ne (rem (succ (var 0)) (succ (Syn.shift j))) zero as h | h with [hi]
  · exact ((cell_at_multiple _ _ _ _ _ h).eqTrans (column_product_at _ _ _ _ _).eqSymm).eqTrans
      (masked_at_multiple _ _ _ _ _ (Common.one_le_succ _) hi h).eqSymm
  · exact (cell_at_nonmultiple _ _ _ _ _ h).eqTrans
      (masked_at_nonmultiple _ _ _ _ _ (Common.one_le_succ _) h).eqSymm

private theorem multiples_product (a b : PTm 2) (d X x : PTm n) (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] sum (multiplesBody (columnProduct a b)) (quo X d) (GaussianRationalMultiplesRange.data d X (pairT d x)) ≐
      qmul (inst2 a d x) (sum (shiftBody b) (quo X d) x) := by
  let z := pairT (inst2 a d x) x
  have rows : Γ ⊢[PRAAx] GaussianRationalFiniteSum.termsEqual (multiplesBody (columnProduct a b))
      (multiplyBody (shiftBody b)) (quo X d) (GaussianRationalMultiplesRange.data d X (pairT d x)) z := by
    ipra_enter [hi] with [hd] using
      [subst_ap2, GaussianRationalMultiplesRange.subst_data, subst_pairT, z, subst_inst2, one]
    have div := Division.quo_eq_mul (Common.pos_of_one_le hd) (.eqRefl (Syn.shift d * succ (var 0)))
    refine (multiples_body_at _ _ _ _ _).eqTrans ((column_product_at _ _ _ _ _).eqTrans ?_)
    refine Prf.eqTrans ?_ (multiply_body_at _ _ _ _).eqSymm
    rw [inst2_shiftBody]
    exact qmul_congr (.eqRefl _) (congrInst2 b div (.eqRefl _))
  exact (GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ rows).eqTrans (sum_multiply _ _ _ _)

theorem column_as_positive_pairs (a b : PTm 2) (j X x : PTm n) :
    Γ ⊢[PRAAx] column (cellBody a b) j X x ≐
      qmul (inst2 a (succ j) x) (sum (shiftBody b) (quo X (succ j)) x) :=
  (column_mask a b j X x).eqTrans
    ((sum_positive_multiples _ (succ j) X (pairT (succ j) x) (Common.one_le_succ _)).eqTrans
      (multiples_product a b (succ j) X x (Common.one_le_succ _)))

/-- A positive-divisor row of the usual hyperbolic sum, at data (X,x). -/
def factorBody (a b : PTm 2) : PTm 2 :=
  qmul (inst2 a (succ (var 0)) (sndT (var 1)))
    (sum (shiftBody b) (quo (fstT (var 1)) (succ (var 0))) (sndT (var 1)))

theorem factor_body_at (a b : PTm 2) (j X x : PTm n) :
    Γ ⊢[PRAAx] inst2 (factorBody a b) j (pairT X x) ≐
      qmul (inst2 a (succ j) x) (sum (shiftBody b) (quo X (succ j)) x) := by
  simp only [factorBody,inst2,subst_qmul,subst_reindex2,GaussianRationalFiniteSum.subst_sum,
    subst_ap2,subst_fstT,subst_sndT,ConciseIPRA.PTm.subst_succ,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  exact qmul_congr (congrInst2 a (.eqRefl _) (snd_pair _ _))
    (GaussianRationalFiniteSum.sum_index_congr _ (congrAp2 quoF (fst_pair _ _) (.eqRefl _)) (snd_pair _ _))

/-- Exact finite regrouping by the two positive factors satisfying d*k ≤ X. -/
theorem finite_hyperbola (a b : PTm 2) (X x : PTm n) :
    Γ ⊢[PRAAx] rowFirst (cellBody a b) X X x ≐ sum (factorBody a b) X (pairT X x) := by
  refine (GaussianRationalFubini.fubini _ _ _ _).eqTrans ?_
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hi] using [subst_pairT]
  rw [← GaussianRationalFubini.column_sum_body_at]
  exact (column_sum_at _ _ _ _).eqTrans
    ((column_as_positive_pairs _ _ _ _ _).eqTrans (factor_body_at _ _ _ _ _).eqSymm)

/-- Any cell whose divisor strictly exceeds the dividend vanishes. -/
theorem cell_zero_past_dividend (a b : PTm 2) (i j x : PTm n)
    (h : Γ ⊢[PRAAx] le (succ i) j) :
    Γ ⊢[PRAAx] inst3 (cellBody a b) i j x ≐ qzero := by
  have miss : Γ ⊢[PRAAx] neg (dvd (succ j) (succ i)) :=
    .impI (le_lt_absurd _ (dvd_le' (Common.succ_pos _) Prf.hyp0 (Common.succ_pos _)) (Order.lt_succ_of_le h.wk))
  rw [cell_body_at]
  exact cell_at_nonmultiple a b (succ i) (succ j) x miss

/-- Trim the zero divisor tail beyond the dividend in a hyperbolic matrix row. -/
theorem row_trim_past_dividend (a b : PTm 2) (i X x : PTm n)
    (hi : Γ ⊢[PRAAx] lt i X) :
    Γ ⊢[PRAAx] row (cellBody a b) i X x ≐ row (cellBody a b) i (succ i) x := by
  have padding : Γ ⊢[PRAAx] zeroTail (rowBody (cellBody a b)) (succ i) X (pairT i x) := by
    ipra_enter [hj, hle] using [subst_pairT, ConciseIPRA.PTm.subst_succ]
    rw [← GaussianRationalFubini.row_body_at]
    exact (row_entry _ _ _ _).eqTrans (cell_zero_past_dividend _ _ _ _ _ hle)
  exact sum_without_zero_tail (rowBody (cellBody a b)) (succ i) X (pairT i x) hi padding

/-- Identify a 0-indexed convolution sum with a positive-divisor row when the 0-th term vanishes. -/
theorem positive_divisor_row_of_zero_first (a b rowTerm : PTm 2) (i x y : PTm n)
    (h0 : Γ ⊢[PRAAx] inst2 rowTerm zero y ≐ qzero)
    (hpos : Γ ⊢[PRAAx] .all (lt (var 0) (succ (Syn.shift i)) ⟶
      inst2 rowTerm (succ (var 0)) (Syn.shift y) ≐
        inst3 (cellBody a b) (Syn.shift i) (var 0) (Syn.shift x))) :
    Γ ⊢[PRAAx] sum rowTerm (succ (succ i)) y ≐ row (cellBody a b) i (succ i) x := by
  let m := succ i
  have terms : Γ ⊢[PRAAx] termsEqual (shiftBody rowTerm) (rowBody (cellBody a b)) m y (pairT i x) := by
    ipra_enter [hj] using [m, subst_pairT, ConciseIPRA.PTm.subst_succ]
    rw [inst2_shiftBody, ← GaussianRationalFubini.row_body_at]
    exact (hpos.allOpen.wk.impE hj).eqTrans (row_entry _ _ _ _).eqSymm
  have rest := GaussianRationalFiniteSum.sum_congr_bounded (shiftBody rowTerm)
    (rowBody (cellBody a b)) m y (pairT i x) terms
  exact (sum_shift_first _ _ _).eqTrans
    ((qadd_congr h0 rest).eqTrans (qzero_add _ (sum_canonical _ _ _)))

/-- Convert a row-wise divisor convolution into a hyperbolic factor sum. -/
theorem divisor_convolution_as_hyperbola (a b convBody : PTm 2) (X x : PTm n)
    (hrows : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift X) ⟶
      row (cellBody a b) (var 0) (succ (var 0)) (Syn.shift x) ≐ inst2 convBody (var 0) (Syn.shift x))) :
    Γ ⊢[PRAAx] sum convBody X x ≐ sum (factorBody a b) X (pairT X x) := by
  have divRows : Γ ⊢[PRAAx] rowFirst (cellBody a b) X X x ≐ sum convBody X x := by
    refine GaussianRationalFiniteSum.sum_congr_bounded (rowSumBody (cellBody a b)) convBody X
      (pairT X x) x ?_
    ipra_enter [hj] using [subst_pairT]
    rw [← GaussianRationalFubini.row_sum_body_at]
    exact (row_sum_at _ _ _ _).eqTrans
      ((row_trim_past_dividend _ _ _ _ _ hj).eqTrans (hrows.allOpen.wk.impE hj))
  exact divRows.eqSymm.eqTrans (finite_hyperbola a b X x)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedGaussianDirichletHyperbola
