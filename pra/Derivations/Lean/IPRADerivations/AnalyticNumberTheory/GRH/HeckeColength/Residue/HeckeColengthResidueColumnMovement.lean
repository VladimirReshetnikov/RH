import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Residue.HeckeColengthResidueColumnSign
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Residue.HeckeColengthResidueDeterminantCongruence
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Residue.HeckeColengthResidueMatrixRelation

/-! Move one column to the right in the actual scalar residue determinant. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthResidueColumnMovement

open_ipra exports
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell subst_cell)
open LeanProofs.IPRA.Analysis.GaussianRationalFiberVandermonde (table subst_table table_lookup)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr add_lt_left)
open LeanProofs.IPRA.Foundations.RuntimeAdjacentPermutationSwap
  (tau tau_congr tau_range tau_left tau_right tau_other)
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel sel_zero sel_one)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthPackedProducts (productTable subst_productTable)
open HeckeColengthResidueColumnSign
  (exchangeResidueColumns subst_exchangeResidueColumns exchange_residue_columns_at scalar_residue_column_exchange_sign)
open HeckeColengthResidueDeterminant (residueDeterminant subst_residueDeterminant residue_determinant_coordinate_reduced)
open HeckeColengthResidueDeterminantCongruence (residue_determinant_matrix_congr_at)
open HeckeColengthResidueMatrixRelation (equal_residue_matrices_intro matrixEntryContext
  matrix_entry_row_bound matrix_entry_column_bound matrix_entry_hyp shiftThree)
open HeckeColengthResidueMinorSign (residueSignBit subst_residueSignBit residue_sign_nested)

set_option autoImplicit false
set_option maxHeartbeats 650000

variable {k : ℕ} {Γ : List (Fm PTm k)}

/-- Original address of a column after moving `first` to `last`. -/
def movedColumnAddress (first last c : PTm k) : PTm k :=
  sel (eqb c last) first (sel (eqb (monus first c) zero * eqb (monus (succ c) last) zero) (succ c) c)

ipra_subst movedColumnAddress [sel, subst_eqb, PTm.subst_monus, PTm.subst_mul,
  ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]

theorem moved_column_address_before (first last c : PTm k)
    (hfirst : Γ ⊢[PRAAx] le first last) (hc : Γ ⊢[PRAAx] lt c first) :
    Γ ⊢[PRAAx] movedColumnAddress first last c ≐ c := by
  have outside : Γ ⊢[PRAAx] neg (c ≐ last) := Common.ne_of_lt (lt_of_lt_of_le hc hfirst)
  have low : Γ ⊢[PRAAx] neg (monus first c ≐ zero) :=
    .impI (lt_irrefl c _ (lt_of_lt_of_le hc.wk Prf.hyp0))
  exact (sel_zero (eqb_of_ne outside)).eqTrans
    (sel_zero (mul_eq_zero_of_left (eqb_of_ne low)))

theorem moved_column_address_middle (first last c : PTm k)
    (lo : Γ ⊢[PRAAx] le first c) (hi : Γ ⊢[PRAAx] lt c last) :
    Γ ⊢[PRAAx] movedColumnAddress first last c ≐ succ c :=
  (sel_zero (eqb_of_ne (Common.ne_of_lt hi))).eqTrans
    (sel_one ((congrMul (eqb_of_eq lo) (eqb_of_eq hi)).eqTrans (one_mul one)))

theorem moved_column_address_last (first last c : PTm k)
    (hc : Γ ⊢[PRAAx] c ≐ last) :
    Γ ⊢[PRAAx] movedColumnAddress first last c ≐ first :=
  sel_one (eqb_of_eq hc)

theorem moved_column_address_after (first last c : PTm k)
    (hc : Γ ⊢[PRAAx] lt last c) :
    Γ ⊢[PRAAx] movedColumnAddress first last c ≐ c := by
  have high : Γ ⊢[PRAAx] neg (monus (succ c) last ≐ zero) :=
    .impI (not_succ_le_self c _ (le_trans Prf.hyp0 (le_of_lt hc.wk)))
  exact (sel_zero (eqb_of_ne (Order.ne_symm (Common.ne_of_lt hc)))).eqTrans
    (sel_zero (mul_eq_zero_of_right (eqb_of_ne high)))

private theorem address_congr {first last c first' last' c' : PTm k}
    (a : Γ ⊢[PRAAx] first ≐ first') (b : Γ ⊢[PRAAx] last ≐ last') (h : Γ ⊢[PRAAx] c ≐ c') :
    Γ ⊢[PRAAx] movedColumnAddress first last c ≐ movedColumnAddress first' last' c' := by
  ipra_congr (movedColumnAddress (var 0) (var 1) (var 2) : PTm 3) with [a, b, h]

private theorem address_zero (first c : PTm k) : Γ ⊢[PRAAx] movedColumnAddress first first c ≐ c := by
  refine .orE (lt_or_le c first) ?_ ?_
  · exact moved_column_address_before first first c (le_refl first) Prf.hyp0
  · refine .orE (lt_or_eq_of_le Prf.hyp0) ?_ ?_
    · exact moved_column_address_after first first c Prf.hyp0
    · exact (moved_column_address_last first first c Prf.hyp0.eqSymm).eqTrans Prf.hyp0

private theorem address_step (first last c : PTm k) (h : Γ ⊢[PRAAx] le first last) :
    Γ ⊢[PRAAx] movedColumnAddress first (succ last) c ≐ movedColumnAddress first last (tau last c) := by
  refine .orE (lt_or_le c last) ?_ ?_
  · have below : lt c last :: Γ ⊢[PRAAx] lt c last := Prf.hyp0
    have beforeSucc := lt_of_lt_of_le below (le_succ_self last)
    have fixed := address_congr (.eqRefl first) (.eqRefl last)
      (tau_other last c (Common.ne_of_lt below) (Common.ne_of_lt beforeSucc))
    refine .eqTrans ?_ fixed.eqSymm
    refine .orE (lt_or_le c first) ?_ ?_
    · exact (moved_column_address_before first (succ last) c (le_trans h.wk.wk (le_succ_self last)) Prf.hyp0).eqTrans
        (moved_column_address_before first last c h.wk.wk Prf.hyp0).eqSymm
    · exact (moved_column_address_middle first (succ last) c Prf.hyp0 beforeSucc.wk).eqTrans
        (moved_column_address_middle first last c Prf.hyp0 below.wk).eqSymm
  · refine .orE (lt_or_eq_of_le Prf.hyp0) ?_ ?_
    · refine .orE (lt_or_eq_of_le Prf.hyp0) ?_ ?_
      · have beyond : lt (succ last) c :: lt last c :: le last c :: Γ ⊢[PRAAx] lt (succ last) c := Prf.hyp0
        have fixed := tau_other last c
          (Order.ne_symm (Common.ne_of_lt (lt_of_le_of_lt (le_succ_self last) beyond)))
          (Order.ne_symm (Common.ne_of_lt beyond))
        exact (moved_column_address_after first (succ last) c beyond).eqTrans
          ((address_congr (.eqRefl first) (.eqRefl last) fixed).eqTrans
            (moved_column_address_after first last c (lt_of_le_of_lt (le_succ_self last) beyond))).eqSymm
      · have atNext : (succ last ≐ c) :: lt last c :: le last c :: Γ ⊢[PRAAx] succ last ≐ c := Prf.hyp0
        have edge := (tau_congr (.eqRefl last) atNext.eqSymm).eqTrans (tau_right last)
        exact (moved_column_address_last first (succ last) c atNext.eqSymm).eqTrans
          (moved_column_address_last first last (tau last c) edge).eqSymm
    · have atLast : (last ≐ c) :: le last c :: Γ ⊢[PRAAx] last ≐ c := Prf.hyp0
      have lo := le_congr (.eqRefl first) atLast h.wk.wk
      have hi := lt_congr atLast (.eqRefl (succ last)) (le_refl (succ last))
      have next := (tau_congr (.eqRefl last) atLast.eqSymm).eqTrans (tau_left last)
      have read := (address_congr (.eqRefl first) (.eqRefl last) next).eqTrans
        (moved_column_address_after first last (succ last) (le_refl (succ last)))
      exact (moved_column_address_middle first (succ last) c lo hi).eqTrans
        ((congrSucc atLast.eqSymm).eqTrans read.eqSymm)

private def movementBody : PTm 3 :=
  let data := var 2
  cell (fstT (sndT data)) (var 0)
    (movedColumnAddress (fstT (fstT data)) (sndT (fstT data)) (var 1))

/-- Pack the square matrix with column `first` moved right by `N` positions. -/
def moveResidueColumn (A m first N : PTm k) : PTm k :=
  table movementBody m m (pairT (pairT first (first+N)) (pairT A zero))

ipra_subst moveResidueColumn [subst_table, subst_pairT, PTm.subst_add, ConciseIPRA.PTm.subst_zero]

theorem move_residue_column_at (A m first N i j : PTm k)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] cell (moveResidueColumn A m first N) i j ≐
      cell A i (movedColumnAddress first (first+N) j) := by
  let edge := pairT first (first+N)
  let rest := pairT A zero
  refine (table_lookup movementBody m m (pairT edge rest) i j hi hj).eqTrans ?_
  simp only [movementBody, subst_cell, subst_movedColumnAddress, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  have firstRead := (congrFst (fst_pair (Γ := Γ) edge rest)).eqTrans (fst_pair first (first+N))
  have lastRead := (congrSnd (fst_pair (Γ := Γ) edge rest)).eqTrans (snd_pair first (first+N))
  have tableRead := (congrFst (snd_pair (Γ := Γ) edge rest)).eqTrans (fst_pair A zero)
  exact entry_congr (entry_congr tableRead (.eqRefl i)) (address_congr firstRead lastRead (.eqRefl j))

private def detAt (R U A m : PTm k) : PTm k :=
  entry (residueDeterminant (modulus R) (productTable R one) (width R) U A m) zero

ipra_subst detAt [subst_entry, subst_residueDeterminant, modulus, width, subst_productTable,
  subst_fstT, subst_sndT, ConciseIPRA.PTm.subst_zero, ConciseIPRA.PTm.subst_succ]

private theorem det_congr_cells (R U A B m : PTm k)
    (hq : Γ ⊢[PRAAx] le one (modulus R)) (hD : Γ ⊢[PRAAx] width R ≐ one)
    (cells : matrixEntryContext (width R) m Γ ⊢[PRAAx]
      cell (shiftThree A) (var 2) (var 1) ≐ cell (shiftThree B) (var 2) (var 1)) :
    Γ ⊢[PRAAx] detAt R U A m ≐ detAt R U B m := by
  have hl : Γ ⊢[PRAAx] lt zero (width R) :=
    lt_congr (.eqRefl _) hD.eqSymm (Order.lt_succ_of_le (le_refl zero))
  exact residue_determinant_matrix_congr_at (modulus R) (productTable R one) (width R) U A B m zero hq hl
    (equal_residue_matrices_intro (modulus R) (width R) m A B
      (congrAp2 remF (entry_congr cells (.eqRefl (var 0))) (.eqRefl (shiftThree (modulus R)))))

private theorem movement_zero (R U A m first : PTm k)
    (hq : Γ ⊢[PRAAx] le one (modulus R)) (hD : Γ ⊢[PRAAx] width R ≐ one) :
    Γ ⊢[PRAAx] detAt R U (moveResidueColumn A m first zero) m ≐ detAt R U A m := by
  refine det_congr_cells R U _ _ m hq hD ?_
  let Δ := matrixEntryContext (width R) m Γ
  let A' := shiftThree A
  let m' := shiftThree m
  let f' := shiftThree first
  let i : PTm (k+3) := var 2
  let j : PTm (k+3) := var 1
  have hi : Δ ⊢[PRAAx] lt i m' := matrix_entry_row_bound (width R) m
  have hj : Δ ⊢[PRAAx] lt j m' := matrix_entry_column_bound (width R) m
  have read := move_residue_column_at A' m' f' zero i j hi hj
  have address := (address_congr (Γ := Δ) (.eqRefl f') (add_zero f') (.eqRefl j)).eqTrans (address_zero f' j)
  simpa only [Δ, A', m', f', i, j, shiftThree, Syn.shift, subst_moveResidueColumn, ConciseIPRA.PTm.subst_zero, cell] using
    read.eqTrans (entry_congr (entry_congr (.eqRefl A') (.eqRefl i)) address)

private theorem movement_step (R U A m first t : PTm k)
    (hq : Γ ⊢[PRAAx] le one (modulus R)) (hD : Γ ⊢[PRAAx] width R ≐ one)
    (h : Γ ⊢[PRAAx] lt (succ (first+t)) m) :
    Γ ⊢[PRAAx] detAt R U (moveResidueColumn A m first (succ t)) m ≐
      detAt R U (exchangeResidueColumns (moveResidueColumn A m first t) m (first+t)) m := by
  refine det_congr_cells R U _ _ m hq hD ?_
  let Δ := matrixEntryContext (width R) m Γ
  let A' := shiftThree A
  let m' := shiftThree m
  let f' := shiftThree first
  let t' := shiftThree t
  let last := f'+t'
  let i : PTm (k+3) := var 2
  let j : PTm (k+3) := var 1
  have hi : Δ ⊢[PRAAx] lt i m' := matrix_entry_row_bound (width R) m
  have hj : Δ ⊢[PRAAx] lt j m' := matrix_entry_column_bound (width R) m
  have lastLive : Δ ⊢[PRAAx] lt (succ last) m' := by
    simpa only [Δ, last, m', f', t', shiftThree, Fm.shift, Syn.shift, subst_lt, PTm.subst_add,
      ConciseIPRA.PTm.subst_succ] using matrix_entry_hyp (width R) m h
  have main := move_residue_column_at A' m' f' (succ t') i j hi hj
  have movedAddress := (address_congr (Γ := Δ) (.eqRefl f') (add_succ f' t') (.eqRefl j)).eqTrans
    (address_step f' last j (le_add_right f' t'))
  have afterSwap := exchange_residue_columns_at (moveResidueColumn A' m' f' t') m' last i j hi hj
  have old := move_residue_column_at A' m' f' t' i (tau last j) hi (tau_range m' last j lastLive hj)
  simpa only [Δ, A', m', f', t', last, i, j, shiftThree, Syn.shift, subst_moveResidueColumn,
    subst_exchangeResidueColumns, PTm.subst_add, ConciseIPRA.PTm.subst_succ] using
    main.eqTrans ((entry_congr (entry_congr (.eqRefl A') (.eqRefl i)) movedAddress).eqTrans
      (afterSwap.eqTrans old).eqSymm)

private theorem sign_succ (q t a : PTm k) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] rem (monus q one * rem (residueSignBit q (par t) * a) q) q ≐
      rem (residueSignBit q (par (succ t)) * a) q := by
  have weight : Γ ⊢[PRAAx] residueSignBit q one ≐ monus q one := sel_one (.eqRefl one)
  have oneParity : Γ ⊢[PRAAx] par (one : PTm k) ≐ one :=
    (par_succ zero).eqTrans ((congrMonus (.eqRefl one) par_zero).eqTrans (monus_zero one))
  have nextParity : Γ ⊢[PRAAx] par (one + par t) ≐ par (succ t) :=
    (congrAp1 parF (congrAdd oneParity.eqSymm (.eqRefl (par t)))).eqTrans
      ((par_add one t).eqSymm.eqTrans (congrAp1 parF ((add_comm one t).eqTrans (succ_eq_add_one t).eqSymm)))
  have weightNext : Γ ⊢[PRAAx] residueSignBit q (par (one+par t)) ≐ residueSignBit q (par (succ t)) := by
    ipra_congr (residueSignBit (var 0) (var 1) : PTm 2) with [.eqRefl q, nextParity]
  exact (congrAp2 remF (congrMul weight.eqSymm (.eqRefl _)) (.eqRefl q)).eqTrans
    ((residue_sign_nested q one (par t) a hq (.orI₂ (.eqRefl one)) (par_cases t)).eqTrans
      (congrAp2 remF (congrMul weightNext (.eqRefl a)) (.eqRefl q)))

/-- Moving a column to the right applies the parity of the number of
intervening columns to the literal scalar residue determinant. -/
theorem scalar_residue_column_movement_sign (R U A m first N : PTm k)
    (hq : Γ ⊢[PRAAx] le two (modulus R)) (hD : Γ ⊢[PRAAx] width R ≐ one)
    (hn : Γ ⊢[PRAAx] lt (first+N) m) :
    let q := modulus R
    let T := productTable R one
    let D := width R
    Γ ⊢[PRAAx] entry (residueDeterminant q T D U (moveResidueColumn A m first N) m) zero ≐
      rem (residueSignBit q (par N) * entry (residueDeterminant q T D U A m) zero) q := by
  intro q T D
  let R' := Syn.shift R
  let U' := Syn.shift U
  let A' := Syn.shift A
  let m' := Syn.shift m
  let f' := Syn.shift first
  let N' := Syn.shift N
  let q' := modulus R'
  let t : PTm (k+1) := var 0
  let I : Fm PTm (k+1) := detAt R' U' (moveResidueColumn A' m' f' t) m' ≐
    rem (residueSignBit q' (par t) * detAt R' U' A' m') q'
  have atN : Γ ⊢[PRAAx] I.subst (Syn.inst N) := by
    refine qfIndUpTo N trivial ?_ ?_
    · have q1 := le_trans le_one_two hq
      have sign : Γ ⊢[PRAAx] residueSignBit q (par zero) ≐ one := sel_zero par_zero
      have hl : Γ ⊢[PRAAx] lt zero D :=
        lt_congr (.eqRefl _) hD.eqSymm (Order.lt_succ_of_le (le_refl zero))
      have reduced := residue_determinant_coordinate_reduced q T D U A m zero q1 hl
      have same := (congrAp2 remF ((congrMul sign (.eqRefl (detAt R U A m))).eqTrans
        (one_mul _)) (.eqRefl q)).eqTrans reduced
      simpa only [I, R', U', A', m', f', t, q', Fm.subst_eq, subst_detAt, subst_moveResidueColumn,
        subst_residueSignBit, modulus, subst_fstT, rem, par, subst_ap2, subst_ap1, PTm.subst_mul,
        Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using
        (movement_zero R U A m first q1 hD).eqTrans same.eqSymm
    · refine .impI ?_
      let Δ := lt t N' :: I :: Γ.map Fm.shift
      have qShift : Γ.map Fm.shift ⊢[PRAAx] le two (Syn.shift (modulus R)) := shift_two_le hq
      have q2 : Δ ⊢[PRAAx] le two q' := by
        simpa only [Δ, q', R', Syn.shift, modulus, subst_fstT] using qShift.wk.wk
      have d1 : Δ ⊢[PRAAx] width R' ≐ one := by
        simpa only [Δ, R', Fm.shift, Fm.subst_eq, width, Syn.shift, subst_fstT, subst_sndT,
          ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero] using hD.shift.wk.wk
      have horizon : Δ ⊢[PRAAx] lt (f'+N') m' := by
        simpa only [Δ, f', N', m', Syn.shift, PTm.subst_add] using (Order.shift_lt hn).wk.wk
      have active := lt_of_le_of_lt (add_lt_left f' (Prf.hyp0 : Δ ⊢[PRAAx] lt t N')) horizon
      have exchange := movement_step R' U' A' m' f' t (le_trans le_one_two q2) d1 active
      have signed := scalar_residue_column_exchange_sign R' U' (moveResidueColumn A' m' f' t) m' (f'+t) q2 d1 active
      have old : Δ ⊢[PRAAx] I := Prf.hyp0.wk
      have instOld := congrAp2 remF (congrMul (.eqRefl (monus q' one)) old) (.eqRefl q')
      have step := exchange.eqTrans (signed.eqTrans (instOld.eqTrans (sign_succ q' t (detAt R' U' A' m') (le_trans le_one_two q2))))
      simpa only [I, Δ, R', U', A', m', f', N', t, q', Fm.subst_eq, subst_detAt, subst_moveResidueColumn,
        subst_residueSignBit, modulus, subst_fstT, rem, par, subst_ap2, subst_ap1, PTm.subst_mul, Syn.subst_var,
        Syn.repl_zero, subst_repl_shift] using step
  have result : Γ ⊢[PRAAx] detAt R U (moveResidueColumn A m first N) m ≐
      rem (residueSignBit q (par N) * detAt R U A m) q := by
    simpa only [I, R', U', A', m', f', t, q', q, Fm.subst_eq, subst_detAt, subst_moveResidueColumn,
      subst_residueSignBit, modulus, subst_fstT, rem, par, subst_ap2, subst_ap1, PTm.subst_mul, Syn.subst_var,
      Syn.inst_zero, Syn.subst_inst_shift] using atN
  exact result

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthResidueColumnMovement
