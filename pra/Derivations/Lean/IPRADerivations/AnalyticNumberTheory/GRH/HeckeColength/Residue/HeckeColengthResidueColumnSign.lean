import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Residue.HeckeColengthResidueLaplace
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Residue.HeckeColengthResidueFoldExchange
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Residue.HeckeColengthFiniteInvolution
import IPRADerivations.Core.BinderTactics

/-! Adjacent column exchange in the literal scalar residue determinant. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthResidueColumnSign

open_ipra exports
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminant (wordCode subst_wordCode)
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell subst_cell)
open LeanProofs.IPRA.Analysis.GaussianRationalFiberVandermonde (table subst_table table_lookup)
open LeanProofs.IPRA.Foundations.ChineseRemainder (rem_of_balanced_add)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.Foundations.RuntimeAdjacentPermutationSwap
  (tau subst_tau tau_range tau_involution tau_congr rankSwap subst_rankSwap retained_transport
    rank_involution retained_parity_flip digit_congr swapped_digit sumSwapBody sum_swap_body_at)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (count subst_count digit digit_bound)
open HeckeColengthFiniteInvolution (rem_sum_add_zero_of_involution)
open HeckeColengthMonicTensor (monicProductWord)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthPackedProducts (productTable subst_productTable)
open HeckeColengthResidueAlgebra (productFold subst_productFold product_fold_congr_bounded)
open HeckeColengthResidueDeterminant (productTerm factorBody factorData factor_body_at subst_factorData
  residueDeterminant signedResidueTerm subst_signedResidueTerm residue_determinant_as_signed_sum_at
  signed_residue_cross_pair_zero residue_determinant_coordinate_reduced)
open HeckeColengthResidueFoldExchange (monic_raw_product_fold_adjacent)
open HeckeColengthResidueLaplace (scalar_monic_tensor_dimensions)
open HeckeColengthResidueUnitDeterminant (rawPacketFromTensor)

set_option autoImplicit false
set_option maxHeartbeats 650000

variable {k : ℕ} {Γ : List (Fm PTm k)}

private def exchangeColumnBody : PTm 3 :=
  cell (fstT (var 2)) (var 0) (tau (sndT (var 2)) (var 1))

/-- Exchange two adjacent columns of the stored residue matrix. -/
def exchangeResidueColumns (A m j : PTm k) : PTm k :=
  table exchangeColumnBody m m (pairT A j)

ipra_subst exchangeResidueColumns [subst_table, subst_pairT]

theorem exchange_residue_columns_at (A m j r c : PTm k)
    (hr : Γ ⊢[PRAAx] lt r m) (hc : Γ ⊢[PRAAx] lt c m) :
    Γ ⊢[PRAAx] cell (exchangeResidueColumns A m j) r c ≐ cell A r (tau j c) := by
  refine (table_lookup exchangeColumnBody m m (pairT A j) r c hr hc).eqTrans ?_
  simp only [exchangeColumnBody, subst_cell, subst_tau, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  exact entry_congr (entry_congr (fst_pair A j) (.eqRefl r)) (tau_congr (snd_pair A j) (.eqRefl c))

private theorem scalar_product_fold_adjacent (f : PTm 2) (R U m j x : PTm k)
    (hq : Γ ⊢[PRAAx] le two (modulus R)) (hD : Γ ⊢[PRAAx] width R ≐ one)
    (hj : Γ ⊢[PRAAx] lt (succ j) m) :
    let q := modulus R
    let T := productTable R one
    let D := width R
    Γ ⊢[PRAAx] productFold f q T D U m x ≐ productFold (sumSwapBody f) q T D U m (pairT j x) := by
  intro q T D
  let C := monicProductWord q one zero
  let P := rawPacketFromTensor q one C zero
  let Q := modulus P
  let S := productTable P C
  let E := width P
  have compare := scalar_monic_tensor_dimensions R hq hD
  have small : Γ ⊢[PRAAx] lt zero (pw q one) :=
    lt_congr (.eqRefl _) (pw_one q).eqSymm (le_trans le_one_two hq)
  have main := monic_raw_product_fold_adjacent f q one zero zero U m j x hq (le_refl one) small hj
  have same (g : PTm 2) (y : PTm k) :
      Γ ⊢[PRAAx] productFold g Q S E U m y ≐ productFold g q T D U m y := by
    ipra_congr (productFold g (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) : PTm 6)
      with [compare.andE₁, compare.andE₂.andE₂, compare.andE₂.andE₁, .eqRefl U, .eqRefl m, .eqRefl y]
  exact (same f x).eqSymm.eqTrans (main.eqTrans (same (sumSwapBody f) (pairT j x)))

/-- Swapping the table columns and swapping the retained permutation
positions give the same literal folded product. -/
theorem scalar_column_exchange_product_term (R U A m j s : PTm k)
    (hq : Γ ⊢[PRAAx] le two (modulus R)) (hD : Γ ⊢[PRAAx] width R ≐ one)
    (hs : Γ ⊢[PRAAx] lt s (count m)) (hj : Γ ⊢[PRAAx] lt (succ j) m) :
    let q := modulus R
    let T := productTable R one
    let D := width R
    Γ ⊢[PRAAx] productTerm q T D U (exchangeResidueColumns A m j) m s ≐
      productTerm q T D U A m (rankSwap m j s) := by
  intro q T D
  let B := exchangeResidueColumns A m j
  let x := factorData B m (wordCode m s)
  let y := factorData A m (wordCode m (rankSwap m j s))
  have reorder := scalar_product_fold_adjacent factorBody R U m j x hq hD hj
  refine reorder.eqTrans (product_fold_congr_bounded (sumSwapBody factorBody) factorBody q T D U m
    (pairT j x) y ?_)
  ipra_enter [hi] with [hs, hj] using [B, x, y]
  have hi' := tau_range _ _ (var 0) hj hi
  have rows := (digit_congr (.eqRefl _) (retained_transport _ _ _ hs hj).andE₂ (.eqRefl (var 0))).eqTrans
    (swapped_digit _ _ _ (var 0) hj hi)
  exact ((sum_swap_body_at factorBody _ (var 0) _).eqTrans (factor_body_at _ _ _ (tau _ (var 0)))).eqTrans
    ((exchange_residue_columns_at _ _ _ _ (tau _ (var 0)) (digit_bound _ _ _ hi') hi').eqTrans
      ((entry_congr (entry_congr (.eqRefl _) rows.eqSymm) (tau_involution _ (var 0))).eqTrans
        (factor_body_at _ _ _ (var 0)).eqSymm))

private def exchangeData (R U A m j l : PTm k) : PTm k :=
  pairVector 6 ![R,U,A,exchangeResidueColumns A m j,m,j,l]

ipra_subst exchangeData [pairVector, subst_pairT, subst_exchangeResidueColumns]

private def termBody (matrix : Fin 7) : PTm 2 :=
  let data := var 1
  let R := pairVectorField 6 data 0
  signedResidueTerm (modulus R) (productTable R one) (width R) (pairVectorField 6 data 1)
    (pairVectorField 6 data matrix) (pairVectorField 6 data 4) (var 0) (pairVectorField 6 data 6)

private def rankBody : PTm 2 := rankSwap (pairVectorField 6 (var 1) 4) (pairVectorField 6 (var 1) 5) (var 0)

private theorem term_body_at (R U A m j l s : PTm k) (matrix : Fin 7) :
    let columns := ![R,U,A,exchangeResidueColumns A m j,m,j,l]
    Γ ⊢[PRAAx] inst2 (termBody matrix) s (exchangeData R U A m j l) ≐
      signedResidueTerm (modulus R) (productTable R one) (width R) U (columns matrix) m s l := by
  intro columns
  simp only [termBody, inst2, subst_signedResidueTerm, subst_productTable, modulus, width,
    subst_fstT, subst_sndT, subst_pairVectorField, Syn.subst_var, Matrix.cons_val_zero,
    Matrix.cons_val_one, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]
  let read (i : Fin 7) : Γ ⊢[PRAAx] pairVectorField 6 (exchangeData R U A m j l) i ≐ columns i :=
    pairVectorField_eq 6 columns (.eqRefl _) i
  have f0 : columns 0 = R := rfl
  have f1 : columns 1 = U := rfl
  have f4 : columns 4 = m := rfl
  have f6 : columns 6 = l := rfl
  ipra_congr (signedResidueTerm (modulus (var 0)) (productTable (var 0) one) (width (var 0))
    (var 1) (var 2) (var 3) (var 4) (var 5) : PTm 6)
    with [read 0, read 1, read matrix, read 4, .eqRefl s, read 6]
    using [modulus, width, subst_fstT, subst_sndT, one, f0, f1, f4, f6]

private theorem rank_body_at (R U A m j l s : PTm k) :
    Γ ⊢[PRAAx] inst2 rankBody s (exchangeData R U A m j l) ≐ rankSwap m j s := by
  simp only [rankBody, inst2, subst_rankSwap, subst_pairVectorField, Syn.subst_var, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  let data := ![R,U,A,exchangeResidueColumns A m j,m,j,l]
  have f4 : data 4 = m := rfl
  have f5 : data 5 = j := rfl
  ipra_congr (rankSwap (var 0) (var 1) (var 2) : PTm 3)
    with [pairVectorField_eq 6 data (.eqRefl _) 4, pairVectorField_eq 6 data (.eqRefl _) 5, .eqRefl s]
    using [f4, f5, exchangeData, data]

private theorem exchange_rules_at (R U A m j l s : PTm k)
    (hq : Γ ⊢[PRAAx] le two (modulus R)) (hD : Γ ⊢[PRAAx] width R ≐ one)
    (hs : Γ ⊢[PRAAx] lt s (count m)) (hj : Γ ⊢[PRAAx] lt (succ j) m) :
    let x := exchangeData R U A m j l
    let r := inst2 rankBody s x
    Γ ⊢[PRAAx] (lt r (count m) ⋏ (inst2 rankBody r x ≐ s)) ⋏
      (rem (inst2 (termBody 3) s x + inst2 (termBody 2) r x) (modulus R) ≐ zero) := by
  intro x r
  let q := modulus R
  let T := productTable R one
  let D := width R
  let B := exchangeResidueColumns A m j
  let t := rankSwap m j s
  have rank := rank_body_at (Γ := Γ) R U A m j l s
  have live := lt_congr rank.eqSymm (.eqRefl _) (retained_transport m j s hs hj).andE₁
  have inverse := (congrInst2 rankBody rank (.eqRefl x)).eqTrans
    ((rank_body_at R U A m j l t).eqTrans (rank_involution m j s hs hj))
  have original := (congrInst2 (termBody 2) rank (.eqRefl x)).eqTrans (term_body_at R U A m j l t 2)
  have swapped := term_body_at (Γ := Γ) R U A m j l s 3
  have terms := (congrAdd swapped original).eqTrans (add_comm _ _)
  have opposite := signed_residue_cross_pair_zero q T D U A B m s t l (le_trans le_one_two hq)
    (retained_parity_flip m j s hs hj) (scalar_column_exchange_product_term R U A m j s hq hD hs hj).eqSymm
  exact .andI (.andI live inverse) ((congrAp2 remF terms (.eqRefl q)).eqTrans opposite)

/-- The two actual scalar determinants cancel after an adjacent column exchange. -/
theorem scalar_column_exchange_determinants_cancel (R U A m j : PTm k)
    (hq : Γ ⊢[PRAAx] le two (modulus R)) (hD : Γ ⊢[PRAAx] width R ≐ one)
    (hj : Γ ⊢[PRAAx] lt (succ j) m) :
    let q := modulus R
    let T := productTable R one
    let D := width R
    let B := exchangeResidueColumns A m j
    Γ ⊢[PRAAx] rem (entry (residueDeterminant q T D U B m) zero +
      entry (residueDeterminant q T D U A m) zero) q ≐ zero := by
  intro q T D B
  let x := exchangeData R U A m j zero
  let s : PTm (k+1) := var 0
  let r := inst2 rankBody s (Syn.shift x)
  have hl : Γ ⊢[PRAAx] lt zero D :=
    lt_congr (.eqRefl _) hD.eqSymm (Order.lt_succ_of_le (le_refl zero))
  have rules : Γ ⊢[PRAAx] .all (lt s (Syn.shift (count m)) ⟶
      (lt r (Syn.shift (count m)) ⋏ (inst2 rankBody r (Syn.shift x) ≐ s)) ⋏
      (rem (inst2 (termBody 3) s (Syn.shift x) + inst2 (termBody 2) r (Syn.shift x)) (Syn.shift q) ≐ zero)) := by
    ipra_enter [hs] with [hq, hD, hj] using [r, x, q, modulus, width, two, one]
    exact exchange_rules_at _ _ _ _ _ zero (var 0) hq hD hs hj
  have orig := residue_determinant_as_signed_sum_at (termBody 2) q T D U A m zero x hl (by
    ipra_enter [_hs] using [x, q, T, D, modulus, width, one]
    exact term_body_at _ _ _ _ _ zero (var 0) 2)
  have swapped := residue_determinant_as_signed_sum_at (termBody 3) q T D U B m zero x hl (by
    ipra_enter [_hs] using [x, q, T, D, B, modulus, width, one]
    exact term_body_at _ _ _ _ _ zero (var 0) 3)
  have leQ := le_trans le_one_two hq
  refine (congrAp2 remF (congrAdd swapped orig) (.eqRefl q)).eqTrans
    ((rem_add_rems _ _ (Common.pos_of_one_le leQ)).eqSymm.eqTrans ?_)
  exact rem_sum_add_zero_of_involution (termBody 3) (termBody 2) rankBody q (count m) x leQ
    (.allI (.impI ((rules.allOpen.wk.impE Prf.hyp0).andE₁)))
    (.allI (.impI ((rules.allOpen.wk.impE Prf.hyp0).andE₂)))

/-- A single adjacent column exchange applies the sign of minus one
to the actual reduced determinant of the scalar table. -/
theorem scalar_residue_column_exchange_sign (R U A m j : PTm k)
    (hq : Γ ⊢[PRAAx] le two (modulus R)) (hD : Γ ⊢[PRAAx] width R ≐ one)
    (hj : Γ ⊢[PRAAx] lt (succ j) m) :
    let q := modulus R
    let T := productTable R one
    let D := width R
    let a := entry (residueDeterminant q T D U A m) zero
    Γ ⊢[PRAAx] entry (residueDeterminant q T D U (exchangeResidueColumns A m j) m) zero ≐
      rem (monus q one * a) q := by
  intro q T D a
  let B := exchangeResidueColumns A m j
  let b := entry (residueDeterminant q T D U B m) zero
  let c := monus q one
  have q1 := le_trans le_one_two hq
  have pos := Common.pos_of_one_le q1
  have hl : Γ ⊢[PRAAx] lt zero D :=
    lt_congr (.eqRefl _) hD.eqSymm (Order.lt_succ_of_le (le_refl zero))
  have eq : Γ ⊢[PRAAx] c*a+a ≐ q*a :=
    (congrAdd (.eqRefl _) (one_mul a).eqSymm).eqTrans ((add_mul _ _ _).eqSymm.eqTrans
      (congrMul ((add_comm _ _).eqTrans (eq_add_of_le q1).eqSymm) (.eqRefl a)))
  have mulZero : Γ ⊢[PRAAx] rem (q*a) q ≐ zero :=
    (congrAp2 remF (zero_add _).eqSymm (.eqRefl q)).eqTrans ((rem_add_mul' pos).eqTrans (rem_zero q))
  have paired := scalar_column_exchange_determinants_cancel R U A m j hq hD hj
  have opposite := rem_of_balanced_add pos (.eqRefl (b+a)) eq (.eqRefl (rem a q)) (paired.eqTrans mulZero.eqSymm)
  exact (residue_determinant_coordinate_reduced q T D U B m zero q1 hl).eqSymm.eqTrans opposite

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthResidueColumnSign
