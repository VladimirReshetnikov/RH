import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Residue.HeckeColengthResidueDeterminant
import IPRADerivations.Core.SumOrder
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Residue.HeckeColengthResidueLaplace

/-! Separate the literal signed residue determinant into its even and
odd retained permutation sums in the same object language. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthResidueDeterminantBalance

open_ipra exports
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminant (wordCode subst_wordCode)
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell subst_cell)
open LeanProofs.IPRA.Foundations.FiniteSetExponential (rem_of_lt)
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel sel_one sel_zero)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (count subst_count parity subst_parity parity_cases digit digit_bound)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthResidueDeterminant (termsData subst_termsData productTerm subst_productTerm productBody product_body_at
  signTerm signBody sign_body_at signedResidueTerm residueDeterminant residue_determinant_as_signed_sum_at
  factorBody factorData subst_factorData factor_body_at)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthPackedProducts (productTable subst_productTable)
open HeckeColengthResidueAlgebra (productFold subst_productFold product_fold_zero product_fold_succ)
open HeckeColengthResidueLaplace (scalar_residue_product_coordinate)

set_option autoImplicit false
set_option maxHeartbeats 440000

variable {k : ℕ} {Γ : List (Fm PTm k)}

private def parityBody : PTm 2 :=
  let m := sndT (sndT (sndT (var 1)))
  parity m (wordCode m (var 0))

private def partBody (odd : Bool) : PTm 2 :=
  sel (eqb parityBody (if odd then one else zero)) (entry productBody zero) zero

/-- Sum the unsigned retained terms of the indicated parity. -/
def residueDeterminantPart (odd : Bool) (q T D U A m : PTm k) : PTm k :=
  ap2 (sumF (partBody odd)) (count m) (termsData q T D U A m)

private theorem parity_body_at (q T D U A m s : PTm k) :
    Γ ⊢[PRAAx] inst2 parityBody s (termsData q T D U A m) ≐ parity m (wordCode m s) := by
  simp only [parityBody, inst2, termsData, subst_parity, subst_wordCode, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  let d := pairT (pairT D U) (pairT A m)
  have h₁ := snd_pair (Γ := Γ) (pairT q T) d
  have h₂ := (congrSnd h₁).eqTrans (snd_pair (pairT D U) (pairT A m))
  have h₃ := (congrSnd h₂).eqTrans (snd_pair A m)
  ipra_congr (parity (var 0) (wordCode (var 0) (var 1)) : PTm 2)
    with [h₃, .eqRefl s]

private theorem part_body_at (odd : Bool) (q T D U A m s : PTm k) :
    Γ ⊢[PRAAx] inst2 (partBody odd) s (termsData q T D U A m) ≐
      sel (eqb (parity m (wordCode m s)) (if odd then one else zero)) (entry (productTerm q T D U A m s) zero) zero := by
  let x := termsData q T D U A m
  have e : Γ ⊢[PRAAx] entry (inst2 productBody s x) zero ≐ entry (productTerm q T D U A m s) zero :=
    entry_congr (product_body_at q T D U A m s) (.eqRefl zero)
  have h := parity_body_at (Γ := Γ) q T D U A m s
  have bit := Common.congrEqb h (.eqRefl (if odd then one else zero))
  have shape : Γ ⊢[PRAAx] sel (eqb (inst2 parityBody s x) (if odd then one else zero))
      (entry (inst2 productBody s x) zero) zero ≐
      sel (eqb (parity m (wordCode m s)) (if odd then one else zero)) (entry (productTerm q T D U A m s) zero) zero := by
    ipra_congr (sel (var 0) (var 1) zero : PTm 2) with [bit, e]
      using [sel, PTm.subst_add, PTm.subst_mul, PTm.subst_monus, ConciseIPRA.PTm.subst_zero,
        ConciseIPRA.PTm.subst_succ]
  cases odd <;> simpa only [partBody, inst2, sel, subst_eqb, subst_entry, PTm.subst_add, PTm.subst_mul,
    PTm.subst_monus, ConciseIPRA.PTm.subst_zero, ConciseIPRA.PTm.subst_succ, Bool.false_eq_true, if_true,
    if_false] using shape

private def signedBody : PTm 2 := signBody * entry productBody zero

private theorem signed_body_at (q T D U A m s : PTm k) :
    Γ ⊢[PRAAx] inst2 signedBody s (termsData q T D U A m) ≐ signedResidueTerm q T D U A m s zero := by
  simp only [signedBody, inst2, PTm.subst_mul, subst_entry, ConciseIPRA.PTm.subst_zero]
  exact congrMul (sign_body_at q T D U A m s) (entry_congr (product_body_at q T D U A m s) (.eqRefl zero))

private theorem signed_term_balance (q T D U A m s : PTm k) (hq : Γ ⊢[PRAAx] le one q) :
    let x := termsData q T D U A m
    Γ ⊢[PRAAx] rem (inst2 (addBody signedBody (partBody true)) s x) q ≐ rem (inst2 (partBody false) s x) q := by
  intro x
  let b := parity m (wordCode m s)
  let e := entry (productTerm q T D U A m s) zero
  let a := inst2 signedBody s x
  let u := inst2 (partBody true) s x
  let v := inst2 (partBody false) s x
  rw [inst2_addBody]
  have signed : Γ ⊢[PRAAx] a ≐ signTerm q m s * e := signed_body_at q T D U A m s
  have negative : Γ ⊢[PRAAx] u ≐ sel (eqb b one) e zero := part_body_at true q T D U A m s
  have positive : Γ ⊢[PRAAx] v ≐ sel (eqb b zero) e zero := part_body_at false q T D U A m s
  have qPos := Common.pos_of_one_le hq
  refine .orE (parity_cases m (wordCode m s)) ?_ ?_
  · let Δ := (b ≐ zero) :: Γ
    have h : Δ ⊢[PRAAx] b ≐ zero := Prf.hyp0
    have no : Δ ⊢[PRAAx] neg (b ≐ one) := .impI (succ_ne_zero' _ (h.wk.eqSymm.eqTrans Prf.hyp0).eqSymm)
    have sign : Δ ⊢[PRAAx] signTerm q m s ≐ one := sel_zero h
    have sa := signed.wk.eqTrans ((congrMul sign (.eqRefl e)).eqTrans (one_mul e))
    have su := negative.wk.eqTrans (sel_zero (eqb_of_ne no))
    have sv := positive.wk.eqTrans (sel_one (eqb_of_eq h))
    exact congrAp2 remF ((congrAdd sa su).eqTrans ((add_zero e).eqTrans sv.eqSymm)) (.eqRefl q)
  · let Δ := (b ≐ one) :: Γ
    have h : Δ ⊢[PRAAx] b ≐ one := Prf.hyp0
    have no : Δ ⊢[PRAAx] neg (b ≐ zero) := .impI (succ_ne_zero' _ (h.wk.eqSymm.eqTrans Prf.hyp0))
    have sign : Δ ⊢[PRAAx] signTerm q m s ≐ monus q one := sel_one h
    have sa := signed.wk.eqTrans (congrMul sign (.eqRefl e))
    have su := negative.wk.eqTrans (sel_one (eqb_of_eq h))
    have sv := positive.wk.eqTrans (sel_zero (eqb_of_ne no))
    have fold : Δ ⊢[PRAAx] monus q one * e + e ≐ q * e := by
      have hqEq : Δ ⊢[PRAAx] monus q one + one ≐ q :=
        (add_comm _ _).eqTrans (eq_add_of_le hq.wk).eqSymm
      exact (show Δ ⊢[PRAAx] monus q one * e + e ≐ (monus q one + one)*e by ipra_ring).eqTrans
        (congrMul hqEq (.eqRefl e))
    have erase : Δ ⊢[PRAAx] rem (q * e) q ≐ rem zero q :=
      (congrAp2 remF (zero_add (q*e)).eqSymm (.eqRefl q)).eqTrans (rem_add_mul' qPos.wk)
    exact (congrAp2 remF ((congrAdd sa su).eqTrans fold) (.eqRefl q)).eqTrans
      (erase.eqTrans (congrAp2 remF sv.eqSymm (.eqRefl q)))

/-- Adding the odd unsigned sum to the original signed determinant is
congruent to the even unsigned sum. -/
theorem residue_determinant_signed_balance (q T D U A m : PTm k)
    (hq : Γ ⊢[PRAAx] le one q) (hl : Γ ⊢[PRAAx] lt zero D) :
    let C := entry (residueDeterminant q T D U A m) zero
    Γ ⊢[PRAAx] rem (C + residueDeterminantPart true q T D U A m) q ≐
      rem (residueDeterminantPart false q T D U A m) q := by
  intro C
  let x := termsData q T D U A m
  let N := count m
  let Y := residueDeterminantPart true q T D U A m
  let X := residueDeterminantPart false q T D U A m
  let sh := fun (a : PTm k) => Syn.shift a
  let Δ := lt (var 0) (sh N) :: Γ.map Fm.shift
  let s : PTm (k+1) := var 0
  have pval := residue_determinant_as_signed_sum_at signedBody q T D U A m zero x hl (.allI (.impI (by
    have read := signed_body_at (Γ := Δ) (sh q) (sh T) (sh D) (sh U) (sh A) (sh m) s
    simpa only [Δ, sh, s, x, Syn.shift, subst_termsData, ConciseIPRA.PTm.subst_zero] using read)))
  have qPos := Common.pos_of_one_le hq
  have moved := rem_add_congr qPos (rem_eq_of_eq_rem qPos pval) (.eqRefl (rem Y q))
  have split := sum_add (Γ := Γ) signedBody (partBody true) N x
  refine moved.eqTrans ((congrAp2 remF split.eqSymm (.eqRefl q)).eqTrans
    (rem_sum_congr (addBody signedBody (partBody true)) (partBody false) x x N qPos (.allI (.impI ?_))))
  have q1 : Δ ⊢[PRAAx] le one (sh q) := (Order.shift_one_le hq).wk
  have read := signed_term_balance (sh q) (sh T) (sh D) (sh U) (sh A) (sh m) s q1
  simpa only [Δ, sh, s, x, Syn.shift, subst_termsData] using read

/-- If every unsigned retained product coordinate is at most one, each
of the two signed-part sums is bounded by the actual retained count. -/
theorem residue_determinant_part_count_bound (odd : Bool) (q T D U A m : PTm k)
    (bits : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift (count m)) ⟶
      le (entry (productTerm (Syn.shift q) (Syn.shift T) (Syn.shift D) (Syn.shift U) (Syn.shift A)
        (Syn.shift m) (var 0)) zero) one)) :
    Γ ⊢[PRAAx] le (residueDeterminantPart odd q T D U A m) (count m) := by
  let x := termsData q T D U A m
  let N := count m
  refine le_congr (.eqRefl _) (show Γ ⊢[PRAAx] N * one ≐ N by ipra_ring)
    (sum_le_uniform_bound (partBody odd) (x := x) (N := N) (L := one) (.allI (.impI ?_)))
  let sh := fun (a : PTm k) => Syn.shift a
  let Δ := lt (var 0) (sh N) :: Γ.map Fm.shift
  let s : PTm (k+1) := var 0
  let e := entry (productTerm (sh q) (sh T) (sh D) (sh U) (sh A) (sh m) s) zero
  let b := eqb (parity (sh m) (wordCode (sh m) s)) (if odd then one else zero)
  let y := termsData (sh q) (sh T) (sh D) (sh U) (sh A) (sh m)
  have bitBound : Δ ⊢[PRAAx] le e one := bits.allOpen.wk.impE (Prf.hyp0 : Δ ⊢[PRAAx] lt s (sh N))
  have part : Δ ⊢[PRAAx] inst2 (partBody odd) s y ≐ sel b e zero :=
    part_body_at odd (sh q) (sh T) (sh D) (sh U) (sh A) (sh m) s
  have small : Δ ⊢[PRAAx] le (inst2 (partBody odd) s y) one := by
    refine .orE (Common.eqb_zero_or_one (parity (sh m) (wordCode (sh m) s)) (if odd then one else zero)) ?_ ?_
    · exact le_congr (part.wk.eqTrans (sel_zero Prf.hyp0)).eqSymm (.eqRefl one) (zero_le one)
    · exact le_congr (part.wk.eqTrans (sel_one Prf.hyp0)).eqSymm (.eqRefl one) bitBound.wk
  simpa only [Δ, sh, s, x, y, Syn.shift, subst_termsData, ConciseIPRA.PTm.subst_succ,
    ConciseIPRA.PTm.subst_zero] using small

private def scalarFoldEntry (f : PTm 2) (R U b x : PTm k) : PTm k :=
  entry (productFold f (modulus R) (productTable R one) (width R) U b x) zero

ipra_subst scalarFoldEntry [subst_entry, subst_productFold, modulus, width, subst_productTable, subst_fstT, subst_sndT]

private theorem scalar_fold_le_one (f : PTm 2) (R U N x : PTm k)
    (hq : Γ ⊢[PRAAx] le two (modulus R)) (hd : Γ ⊢[PRAAx] width R ≐ one)
    (unit : Γ ⊢[PRAAx] le (entry U zero) one)
    (factors : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N) ⟶
      le (entry (inst2 f (var 0) (Syn.shift x)) zero) one)) :
    Γ ⊢[PRAAx] le (scalarFoldEntry f R U N x) one := by
  let sh := fun (z : PTm k) => Syn.shift z
  let i : PTm (k+1) := var 0
  let I := le (scalarFoldEntry f (sh R) (sh U) i (sh x)) one
  have all : Γ ⊢[PRAAx] I.subst (Syn.inst N) := by
    refine qfIndUpTo N (le_QF _ _) ?_ ?_
    · have atZero := entry_congr (product_fold_zero (Γ := Γ) f (modulus R) (productTable R one) (width R) U x) (.eqRefl zero)
      have base : Γ ⊢[PRAAx] le (scalarFoldEntry f R U zero x) one :=
        le_congr atZero.eqSymm (.eqRefl one) unit
      simpa only [I, sh, i, subst_le, subst_scalarFoldEntry, Syn.subst_var, Syn.inst_zero,
        Syn.subst_inst_shift, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero] using base
    · refine .impI ?_
      let Δ := lt i (sh N) :: I :: Γ.map Fm.shift
      let q := modulus (sh R)
      let X := productFold f q (productTable (sh R) one) (width (sh R)) (sh U) i (sh x)
      let Y := inst2 f i (sh x)
      have old : Δ ⊢[PRAAx] le (entry X zero) one := Prf.hyp0.wk
      have next : Δ ⊢[PRAAx] le (entry Y zero) one := factors.allOpen.wk.wk.impE
        (Prf.hyp0 : Δ ⊢[PRAAx] lt i (sh N))
      have hq' : Δ ⊢[PRAAx] le two q := by
        simpa only [Δ, sh, q, Fm.shift, subst_le, Syn.shift, modulus, subst_fstT, two, one,
          ConciseIPRA.PTm.subst_zero, ConciseIPRA.PTm.subst_succ] using hq.shift.wk.wk
      have hd' : Δ ⊢[PRAAx] width (sh R) ≐ one := by
        simpa only [Δ, sh, Fm.shift, Fm.subst_eq, Syn.shift, width, subst_fstT, subst_sndT, one,
          ConciseIPRA.PTm.subst_zero, ConciseIPRA.PTm.subst_succ] using hd.shift.wk.wk
      have bound : Δ ⊢[PRAAx] le (entry X zero * entry Y zero) one :=
        le_congr (.eqRefl _) (one_mul one) (Common.mul_le_mul old next)
      have atCell := entry_congr (product_fold_succ (Γ := Δ) f q (productTable (sh R) one)
        (width (sh R)) (sh U) i (sh x)) (.eqRefl zero)
      have read := atCell.eqTrans ((scalar_residue_product_coordinate (sh R) X Y hq' hd').eqTrans
        (rem_of_lt (Common.pos_of_one_le (le_trans le_one_two hq')) (lt_of_le_of_lt bound hq')))
      have result : Δ ⊢[PRAAx] le (scalarFoldEntry f (sh R) (sh U) (succ i) (sh x)) one :=
        le_congr read.eqSymm (.eqRefl one) bound
      simpa only [I, sh, i, subst_le, subst_scalarFoldEntry, subst_repl_shift, Syn.subst_var, Syn.repl_zero,
        ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero] using result
  simpa only [I, sh, i, subst_le, subst_scalarFoldEntry, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift,
    ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero] using all

private def scalarUnitEntriesAt (A n i : PTm k) : Fm PTm k :=
  .all (lt (var 0) (Syn.shift n) ⟶ le (entry (cell (Syn.shift A) (Syn.shift i) (var 0)) zero) one)

ipra_subst scalarUnitEntriesAt [subst_entry, subst_cell, Syn.subst_shift, Syn.shift_subst]

/-- The scalar coordinate of every live cell is at most one. -/
def scalarUnitEntries (A n : PTm k) : Fm PTm k :=
  .all (lt (var 0) (Syn.shift n) ⟶ scalarUnitEntriesAt (Syn.shift A) (Syn.shift n) (var 0))

ipra_subst scalarUnitEntries [subst_scalarUnitEntriesAt, Syn.subst_shift, Syn.shift_subst]

private theorem scalar_unit_entry_at (A n i j : PTm k)
    (h : Γ ⊢[PRAAx] scalarUnitEntries A n)
    (hi : Γ ⊢[PRAAx] lt i n) (hj : Γ ⊢[PRAAx] lt j n) :
    Γ ⊢[PRAAx] le (entry (cell A i j) zero) one := by
  have row : Γ ⊢[PRAAx] lt i n ⟶ scalarUnitEntriesAt A n i := by
    ipra_simpa_inst [scalarUnitEntries, Fm.subst_imp, subst_lt, subst_scalarUnitEntriesAt] using Prf.allE i h
  have col : Γ ⊢[PRAAx] lt j n ⟶ le (entry (cell A i j) zero) one := by
    ipra_simpa_inst [scalarUnitEntriesAt, Fm.subst_imp, subst_lt, subst_le, subst_entry, subst_cell,
      ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero] using Prf.allE j (row.impE hi)
  exact col.impE hj

private theorem scalar_product_term_le_one (R U A n s : PTm k)
    (hq : Γ ⊢[PRAAx] le two (modulus R)) (hd : Γ ⊢[PRAAx] width R ≐ one)
    (unit : Γ ⊢[PRAAx] le (entry U zero) one) (cells : Γ ⊢[PRAAx] scalarUnitEntries A n) :
    Γ ⊢[PRAAx] le (entry (productTerm (modulus R) (productTable R one) (width R) U A n s) zero) one := by
  let w := wordCode n s
  let x := factorData A n w
  refine scalar_fold_le_one factorBody R U n x hq hd unit (.allI (.impI ?_))
  let sh := fun (z : PTm k) => Syn.shift z
  let j : PTm (k+1) := var 0
  let Δ := lt j (sh n) :: Γ.map Fm.shift
  let i := digit (sh n) (sh w) j
  have hj : Δ ⊢[PRAAx] lt j (sh n) := Prf.hyp0
  have letters : Δ ⊢[PRAAx] scalarUnitEntries (sh A) (sh n) := by
    simpa only [Δ, sh, Fm.shift, Syn.shift, subst_scalarUnitEntries] using cells.shift.wk
  have live := scalar_unit_entry_at (sh A) (sh n) i j letters (digit_bound _ _ _ hj) hj
  have hit : Δ ⊢[PRAAx] inst2 factorBody j (factorData (sh A) (sh n) (sh w)) ≐ cell (sh A) i j :=
    factor_body_at (sh A) (sh n) (sh w) j
  have result := le_congr (entry_congr hit (.eqRefl zero)).eqSymm (.eqRefl one) live
  simpa only [Δ, sh, x, Syn.shift, subst_factorData] using result

/-- Both parity sums of the literal scalar determinant of a binary
matrix are bounded by the number of retained permutations. -/
theorem scalar_residue_determinant_parts_count_bound (odd : Bool) (R U A n : PTm k)
    (hq : Γ ⊢[PRAAx] le two (modulus R)) (hd : Γ ⊢[PRAAx] width R ≐ one)
    (unit : Γ ⊢[PRAAx] le (entry U zero) one) (cells : Γ ⊢[PRAAx] scalarUnitEntries A n) :
    Γ ⊢[PRAAx] le (residueDeterminantPart odd (modulus R) (productTable R one) (width R) U A n) (count n) := by
  refine residue_determinant_part_count_bound odd (modulus R) (productTable R one) (width R) U A n (.allI (.impI ?_))
  let sh := fun (z : PTm k) => Syn.shift z
  let s : PTm (k+1) := var 0
  let Δ := lt s (sh (count n)) :: Γ.map Fm.shift
  have hq' : Δ ⊢[PRAAx] le two (modulus (sh R)) := by
    simpa only [Δ, sh, Fm.shift, subst_le, Syn.shift, modulus, subst_fstT, two, one,
      ConciseIPRA.PTm.subst_zero, ConciseIPRA.PTm.subst_succ] using hq.shift.wk
  have hd' : Δ ⊢[PRAAx] width (sh R) ≐ one := by
    simpa only [Δ, sh, Fm.shift, Fm.subst_eq, Syn.shift, width, subst_fstT, subst_sndT, one,
      ConciseIPRA.PTm.subst_zero, ConciseIPRA.PTm.subst_succ] using hd.shift.wk
  have unit' : Δ ⊢[PRAAx] le (entry (sh U) zero) one := by
    simpa only [Δ, sh, Fm.shift, subst_le, Syn.shift, subst_entry, ConciseIPRA.PTm.subst_succ,
      ConciseIPRA.PTm.subst_zero] using unit.shift.wk
  have cells' : Δ ⊢[PRAAx] scalarUnitEntries (sh A) (sh n) := by
    simpa only [Δ, sh, Fm.shift, Syn.shift, subst_scalarUnitEntries] using cells.shift.wk
  have term := scalar_product_term_le_one (sh R) (sh U) (sh A) (sh n) s hq' hd' unit' cells'
  simpa only [Δ, sh, s, Syn.shift, modulus, width, subst_productTable, subst_fstT, subst_sndT,
    ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero] using term

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthResidueDeterminantBalance
