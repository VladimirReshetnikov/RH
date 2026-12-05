import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Residue.HeckeColengthResidueDeterminant
import IPRADerivations.Core.SumOrder
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Residue.HeckeColengthResidueLaplace
import IPRADerivations.Core.BinderTactics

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
  have pval := residue_determinant_as_signed_sum_at signedBody q T D U A m zero x hl (by
    ipra_enter [_hs] using [x]
    exact signed_body_at _ _ _ _ _ _ (var 0))
  have qPos := Common.pos_of_one_le hq
  refine (rem_add_congr qPos (rem_eq_of_eq_rem qPos pval) (.eqRefl (rem Y q))).eqTrans
    ((congrAp2 remF (sum_add (Γ := Γ) signedBody (partBody true) N x).eqSymm (.eqRefl q)).eqTrans
      (rem_sum_congr (addBody signedBody (partBody true)) (partBody false) x x N qPos ?_))
  ipra_enter [_hs] with [hq] using [x]
  exact signed_term_balance _ _ _ _ _ _ (var 0) hq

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
    (sum_le_uniform_bound (partBody odd) (x := x) (N := N) (L := one) ?_)
  ipra_enter [hs] using [x]
  refine .orE (Common.eqb_zero_or_one (parity (Syn.shift m) (wordCode (Syn.shift m) (var 0)))
    (if odd then one else zero)) ?_ ?_
  · exact le_congr ((part_body_at odd _ _ _ _ _ _ (var 0)).eqTrans (sel_zero Prf.hyp0)).eqSymm
      (.eqRefl one) (zero_le one)
  · exact le_congr ((part_body_at odd _ _ _ _ _ _ (var 0)).eqTrans (sel_one Prf.hyp0)).eqSymm
      (.eqRefl one) (bits.allOpen.wk.impE hs).wk

private def scalarFoldEntry (f : PTm 2) (R U b x : PTm k) : PTm k :=
  entry (productFold f (modulus R) (productTable R one) (width R) U b x) zero

ipra_subst scalarFoldEntry [subst_entry, subst_productFold, modulus, width, subst_productTable, subst_fstT, subst_sndT]

private theorem scalar_fold_le_one (f : PTm 2) (R U N x : PTm k)
    (hq : Γ ⊢[PRAAx] le two (modulus R)) (hd : Γ ⊢[PRAAx] width R ≐ one)
    (unit : Γ ⊢[PRAAx] le (entry U zero) one)
    (factors : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N) ⟶
      le (entry (inst2 f (var 0) (Syn.shift x)) zero) one)) :
    Γ ⊢[PRAAx] le (scalarFoldEntry f R U N x) one := by
  ipra_qfind_upto N with
    (le (scalarFoldEntry f (Syn.shift R) (Syn.shift U) (var 0) (Syn.shift x)) one) (le_QF _ _) [one]
  · exact le_congr (entry_congr (product_fold_zero (Γ := Γ) f (modulus R) (productTable R one) (width R) U x)
      (.eqRefl zero)).eqSymm (.eqRefl one) unit
  · ipra_step [old, hlt] with [hq, hd] using [modulus, width, one]
    have next := factors.allOpen.wk2.impE hlt
    have bound := le_congr (.eqRefl _) (one_mul one) (Common.mul_le_mul old next)
    exact le_congr ((entry_congr (product_fold_succ f _ _ _ _ (var 0) _) (.eqRefl zero)).eqTrans
      ((scalar_residue_product_coordinate _ _ _ hq hd).eqTrans
        (rem_of_lt (Common.pos_of_one_le (le_trans le_one_two hq)) (lt_of_le_of_lt bound hq)))).eqSymm
      (.eqRefl one) bound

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
  have row : Γ ⊢[PRAAx] scalarUnitEntriesAt A n i := by
    ipra_elim h at i with [hi] using [scalarUnitEntries]
  ipra_elim row at j with [hj] using [scalarUnitEntriesAt]

private theorem scalar_product_term_le_one (R U A n s : PTm k)
    (hq : Γ ⊢[PRAAx] le two (modulus R)) (hd : Γ ⊢[PRAAx] width R ≐ one)
    (unit : Γ ⊢[PRAAx] le (entry U zero) one) (cells : Γ ⊢[PRAAx] scalarUnitEntries A n) :
    Γ ⊢[PRAAx] le (entry (productTerm (modulus R) (productTable R one) (width R) U A n s) zero) one := by
  let w := wordCode n s
  let x := factorData A n w
  refine scalar_fold_le_one factorBody R U n x hq hd unit ?_
  ipra_enter [hj] with [cells] using [x]
  exact le_congr (entry_congr (factor_body_at _ _ _ (var 0)) (.eqRefl zero)).eqSymm (.eqRefl one)
    (scalar_unit_entry_at _ _ _ (var 0) cells (digit_bound _ _ _ hj) hj)

/-- Both parity sums of the literal scalar determinant of a binary
matrix are bounded by the number of retained permutations. -/
theorem scalar_residue_determinant_parts_count_bound (odd : Bool) (R U A n : PTm k)
    (hq : Γ ⊢[PRAAx] le two (modulus R)) (hd : Γ ⊢[PRAAx] width R ≐ one)
    (unit : Γ ⊢[PRAAx] le (entry U zero) one) (cells : Γ ⊢[PRAAx] scalarUnitEntries A n) :
    Γ ⊢[PRAAx] le (residueDeterminantPart odd (modulus R) (productTable R one) (width R) U A n) (count n) := by
  refine residue_determinant_part_count_bound odd (modulus R) (productTable R one) (width R) U A n ?_
  ipra_enter [_hs] with [hq, hd, unit, cells] using [modulus, width, one]
  exact scalar_product_term_le_one _ _ _ _ (var 0) hq hd unit cells

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthResidueDeterminantBalance
