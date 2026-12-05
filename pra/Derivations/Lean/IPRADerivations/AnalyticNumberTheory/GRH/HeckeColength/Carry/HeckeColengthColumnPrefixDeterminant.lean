import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Carry.HeckeColengthColumnPrefixLive

/-!
# The determinant of the computed carrying prefix

At the packet precision, the cumulative scalar is the prime power at the
sum of the prescribed source exponents.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthColumnPrefixDeterminant

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open PacketLanguage (primeCode)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthColumnPrefix
  (carryColumnPrefix subst_carryColumnPrefix carry_column_prefix_zero monic_column_prefix_successor_det_at)
open HeckeColengthColumnPrefixLive (monic_prescribed_column_prefix_live)
open HeckeColengthIrreducibleSearch (firstMonicIrreducibleWord subst_firstMonicIrreducibleWord)
open HeckeColengthMonicTensor (monicProductWord subst_monicProductWord)
open HeckeColengthMonicWordLift (prescribedMonicWord subst_prescribedMonicWord lift_monic_word_lt)
open HeckeColengthNormalizedColumn (divisibleSourceColumn subst_divisibleSourceColumn)
open HeckeColengthPackedMinor (modulus width order selectedMinor)
open HeckeColengthPackedProducts (productTable subst_productTable)
open HeckeColengthPivotMatrix (sourceColumn subst_sourceColumn unitVector)
open HeckeColengthRawPivotUnitReading (raw_packet_modulus_positive)
open HeckeColengthResidueDeterminant (residueDeterminant subst_residueDeterminant residue_determinant_coordinate_reduced)
open HeckeColengthResidueUnitDeterminant (rawPacketFromTensor subst_rawPacketFromTensor)
open HeckeColengthSelectedDeterminant (residueWordVector)
open HeckeColengthSelectedPivot (selected_minor_source_column_reduced)
open TerminalRowMultiplicity (subst_digitRows)

set_option autoImplicit false
set_option maxHeartbeats 660000

variable {k : ℕ} {Γ : List (Fm PTm k)}

private def exponentBody : PTm 2 := entry (var 1) (var 0)

/-- Sum the actual first `N` exponents of the source control word. -/
def columnExponentSum (E N : PTm k) : PTm k := ap2 (sumF exponentBody) N E

ipra_subst columnExponentSum [subst_ap2]

theorem column_exponent_sum_zero (E : PTm k) : Γ ⊢[PRAAx] columnExponentSum E zero ≐ zero :=
  sum_zero exponentBody E

theorem column_exponent_sum_succ (E N : PTm k) :
    Γ ⊢[PRAAx] columnExponentSum E (succ N) ≐ columnExponentSum E N + entry E N := by
  simpa only [columnExponentSum, exponentBody, inst2, subst_entry, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one] using
    (sum_succ (Γ := Γ) exponentBody N E)

/-- A live restriction exponent is at most the sum of its prefix. -/
theorem column_exponent_le_sum (E j N : PTm k) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] le (entry E j) (columnExponentSum E N) := by
  simpa only [columnExponentSum, exponentBody, inst2, subst_entry, Syn.subst_var, Matrix.cons_val_zero,
    Matrix.cons_val_one] using LeanProofs.IPRA.term_le_sum exponentBody (x := E) hj

/-- A live coordinate of the residue determinant in the packet basis. -/
def determinantDigit (P C A m l : PTm k) : PTm k :=
  entry (residueDeterminant (modulus P) (productTable P C) (width P) (unitVector P) A m) l

ipra_subst determinantDigit [subst_entry, subst_residueDeterminant, subst_productTable, modulus, width,
  residueWordVector, subst_digitRows, subst_fstT, subst_sndT]

theorem determinant_digit_congr (P C m l : PTm k) {A B : PTm k} (h : Γ ⊢[PRAAx] A ≐ B) :
    Γ ⊢[PRAAx] determinantDigit P C A m l ≐ determinantDigit P C B m l := by
  ipra_congr (determinantDigit (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
    with [.eqRefl P, .eqRefl C, h, .eqRefl m, .eqRefl l]

theorem combine_power_scale (p q E j x : PTm k) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] rem (pw p (entry E j) * rem (pw p (columnExponentSum E j)*x) q) q ≐
      rem (pw p (columnExponentSum E (succ j))*x) q := by
  let a := columnExponentSum E j
  let e := entry E j
  have sum := column_exponent_sum_succ (Γ := Γ) E j
  have powers : Γ ⊢[PRAAx] pw p e * pw p a ≐ pw p (columnExponentSum E (succ j)) :=
    (mul_comm _ _).eqTrans ((pw_add p a e).eqSymm.eqTrans (congrAp2 powF sum.eqSymm (.eqRefl p)))
  have pos := Common.pos_of_one_le hq
  exact (rem_mul_congr pos (.eqRefl _) (rem_rem' _ pos)).eqTrans
    (congrAp2 remF ((mul_assoc _ _ _).eqSymm.eqTrans (congrMul powers (.eqRefl x))) (.eqRefl q))

theorem shift_divisible_first (p D S A m H N : PTm k) :
    let q := pw p (succ H)
    let C := monicProductWord q D (prescribedMonicWord p (succ H) D)
    let P := rawPacketFromTensor q D C S
    let p' := Syn.shift p
    let D' := Syn.shift D
    let S' := Syn.shift S
    let H' := Syn.shift H
    let A' := Syn.shift A
    let m' := Syn.shift m
    let q' := pw p' (succ H')
    let C' := monicProductWord q' D' (prescribedMonicWord p' (succ H') D')
    let P' := rawPacketFromTensor q' D' C' S'
    (Γ ⊢[PRAAx] divisibleSourceColumn (modulus P) (width P) one (sourceColumn A m zero) m) →
    ((lt (var 0) (Syn.shift N) :: Γ.map Fm.shift) ⊢[PRAAx]
      divisibleSourceColumn (modulus P') (width P') one (sourceColumn A' m' zero) m') := by
  intro q C P p' D' S' H' A' m' q' C' P' first
  simpa only [p', D', H', S', A', m', q', C', P', P, C, q, Fm.shift, Syn.shift,
    subst_divisibleSourceColumn, subst_sourceColumn, subst_rawPacketFromTensor, subst_monicProductWord,
    subst_prescribedMonicWord, width, modulus, subst_fstT, subst_sndT, pw, subst_ap2, one,
    ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero] using first.shift.wk

/-- Cumulative prime-power determinant scaling from any base table `A₀`
and zero/successor-preserving recursion term `seq : PTm (k+1)` over a monic packet. -/
theorem monic_prefix_det_scale_of_step (p D S A₀ E m H N l : PTm k) (seq : PTm (k+1))
    (hpc : Γ ⊢[PRAAx] le one (ap1 primeCode p)) (hD : Γ ⊢[PRAAx] le one D)
    (found : Γ ⊢[PRAAx] lt (firstMonicIrreducibleWord p D) (pw p D)) :
    let q := pw p (succ H)
    let C := monicProductWord q D (prescribedMonicWord p (succ H) D)
    let P := rawPacketFromTensor q D C S
    let p' := Syn.shift p
    let D' := Syn.shift D
    let S' := Syn.shift S
    let H' := Syn.shift H
    let E' := Syn.shift E
    let m' := Syn.shift m
    let l' := Syn.shift l
    let q' := pw p' (succ H')
    let F' := prescribedMonicWord p' (succ H') D'
    let C' := monicProductWord q' D' F'
    let P' := rawPacketFromTensor q' D' C' S'
    let j : PTm (k+1) := var 0
    let Δ := lt j (Syn.shift N) :: Γ.map Fm.shift
    (Γ ⊢[PRAAx] lt l (width P)) →
    (Γ ⊢[PRAAx] Syn.subst (Syn.inst zero) seq ≐ A₀) →
    ((Δ ⊢[PRAAx] le one (ap1 primeCode p')) →
     (Δ ⊢[PRAAx] le one D') →
     (Δ ⊢[PRAAx] lt (firstMonicIrreducibleWord p' D') (pw p' D')) →
     (Δ ⊢[PRAAx] le two q') →
     (Δ ⊢[PRAAx] lt F' (pw q' D')) →
     (Δ ⊢[PRAAx] lt l' (width P')) →
     Syn.shift P = P' →
     Syn.shift C = C' →
     (Δ ⊢[PRAAx] determinantDigit (Syn.shift P) (Syn.shift C) (Syn.subst (Syn.repl (succ j)) seq) m' l' ≐
       rem (pw p' (entry E' j) * determinantDigit (Syn.shift P) (Syn.shift C) seq m' l') (modulus (Syn.shift P)))) →
    (Γ ⊢[PRAAx] determinantDigit P C (Syn.subst (Syn.inst N) seq) m l ≐
      rem (pw p (columnExponentSum E N) * determinantDigit P C A₀ m l) (modulus P)) := by
  intro q C P p' D' S' H' E' m' l' q' F' C' P' j Δ hl hzero hstep
  have hP' : Syn.shift P = P' := by
    simp only [P, C, q, P', C', q', F', p', D', S', H', Syn.shift, subst_rawPacketFromTensor,
      subst_monicProductWord, subst_prescribedMonicWord, pw, subst_ap2, ConciseIPRA.PTm.subst_succ]
  have hC' : Syn.shift C = C' := by
    simp only [C, q, C', q', F', p', D', H', Syn.shift, subst_monicProductWord,
      subst_prescribedMonicWord, pw, subst_ap2, ConciseIPRA.PTm.subst_succ]
  have hp : Γ ⊢[PRAAx] le two p := (prime_of_test hpc).andE₁
  have hq : Γ ⊢[PRAAx] le two q := le_trans hp (le_base_pw (Order.lt_succ_of_le (zero_le H)))
  have qPos := raw_packet_modulus_positive q D C S (le_trans le_one_two hq)
  have baseDet := residue_determinant_coordinate_reduced (modulus P) (productTable P C) (width P)
    (unitVector P) A₀ m l qPos hl
  let I := determinantDigit (Syn.shift P) (Syn.shift C) seq m' l' ≐
    rem (pw p' (columnExponentSum E' j) *
      determinantDigit (Syn.shift P) (Syn.shift C) (Syn.shift A₀) m' l') (modulus (Syn.shift P))
  have upto : Γ ⊢[PRAAx] I.subst (Syn.inst N) := by
    refine qfIndUpTo N trivial ?_ ?_
    · let x := determinantDigit P C A₀ m l
      have e := (congrAp2 powF (column_exponent_sum_zero (Γ := Γ) E) (.eqRefl p)).eqTrans (pw_zero p)
      have scale : Γ ⊢[PRAAx] pw p (columnExponentSum E zero) * x ≐ x :=
        (congrMul e (.eqRefl x)).eqTrans (one_mul x)
      have base := (determinant_digit_congr P C m l hzero).eqTrans
        (baseDet.eqSymm.eqTrans (congrAp2 remF scale.eqSymm (.eqRefl (modulus P))))
      simpa only [I, p', E', m', l', j, Fm.subst_eq, subst_determinantDigit,
        subst_columnExponentSum, pw, rem, subst_ap2, PTm.subst_mul, modulus, subst_fstT, subst_sndT,
        Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using base
    · refine .impI ?_
      let Δ₁ := lt j (Syn.shift N) :: I :: Γ.map Fm.shift
      have past : Δ₁ ⊢[PRAAx] I := Prf.hyp0.wk
      have hpc' : Δ ⊢[PRAAx] le one (ap1 primeCode p') := by
        simpa only [Δ, p', Syn.shift, subst_ap1] using (Order.shift_one_le hpc).wk
      have hD' : Δ ⊢[PRAAx] le one D' := (Order.shift_one_le hD).wk
      have found' : Δ ⊢[PRAAx] lt (firstMonicIrreducibleWord p' D') (pw p' D') := by
        simpa only [Δ, p', D', Syn.shift, pw, subst_ap2, subst_firstMonicIrreducibleWord] using
          (Order.shift_lt found).wk
      have hq' : Δ ⊢[PRAAx] le two q' := le_trans (prime_of_test hpc').andE₁
        (le_base_pw (Order.lt_succ_of_le (zero_le H')))
      have fit := lift_monic_word_lt p' q' D' (firstMonicIrreducibleWord p' D') (le_trans le_one_two hq')
      have hl' : Δ ⊢[PRAAx] lt l' (width P') := by
        rw [← hP']
        simpa only [Δ, l', width, Fm.shift, Syn.shift, subst_lt, subst_fstT, subst_sndT,
          ConciseIPRA.PTm.subst_succ] using (Order.shift_lt hl).wk
      have step : Δ₁ ⊢[PRAAx] determinantDigit (Syn.shift P) (Syn.shift C) (Syn.subst (Syn.repl (succ j)) seq) m' l' ≐
          rem (pw p' (entry E' j) * determinantDigit (Syn.shift P) (Syn.shift C) seq m' l') (modulus (Syn.shift P)) :=
        .impE (hstep hpc' hD' found' hq' fit hl' hP' hC').impI.wk.wk Prf.hyp0
      have pos : Δ₁ ⊢[PRAAx] le one (modulus (Syn.shift P)) := by
        simpa only [Δ₁, Fm.shift, Syn.shift, modulus, subst_le, subst_fstT, one,
          ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero] using (Order.shift_one_le qPos).wk.wk
      have next := step.eqTrans ((congrAp2 remF (congrMul (.eqRefl (pw p' (entry E' j))) past)
        (.eqRefl (modulus (Syn.shift P)))).eqTrans
        (combine_power_scale p' (modulus (Syn.shift P)) E' j
          (determinantDigit (Syn.shift P) (Syn.shift C) (Syn.shift A₀) m' l') pos))
      simpa only [I, p', E', m', l', j, Fm.subst_eq, subst_determinantDigit,
        subst_columnExponentSum, pw, rem, subst_ap2, PTm.subst_mul, modulus, subst_fstT, subst_sndT,
        Syn.subst_var, Syn.repl_zero, subst_repl_shift] using next
  simpa only [I, p', E', m', l', j, Fm.subst_eq, subst_determinantDigit,
    subst_columnExponentSum, pw, rem, subst_ap2, PTm.subst_mul, modulus, subst_fstT, subst_sndT,
    Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using upto

/-- The full computed prefix multiplies the determinant by the prime
power at the sum of its supplied source exponents. -/
theorem monic_prescribed_column_prefix_det_at (p D S A E m H N l : PTm k)
    (hpc : Γ ⊢[PRAAx] le one (ap1 primeCode p)) (hD : Γ ⊢[PRAAx] le one D)
    (found : Γ ⊢[PRAAx] lt (firstMonicIrreducibleWord p D) (pw p D)) (hN : Γ ⊢[PRAAx] le N m) :
    let q := pw p (succ H)
    let C := monicProductWord q D (prescribedMonicWord p (succ H) D)
    let P := rawPacketFromTensor q D C S
    (Γ ⊢[PRAAx] divisibleSourceColumn (modulus P) (width P) one (sourceColumn A m zero) m) →
    (Γ ⊢[PRAAx] lt l (width P)) →
    (Γ ⊢[PRAAx] determinantDigit P C (carryColumnPrefix P C A p E m N) m l ≐
      rem (pw p (columnExponentSum E N) * determinantDigit P C A m l) (modulus P)) := by
  intro q C P first hl
  let seq : PTm (k+1) :=
    carryColumnPrefix (Syn.shift P) (Syn.shift C) (Syn.shift A) (Syn.shift p) (Syn.shift E) (Syn.shift m) (var 0)
  have hzero : Γ ⊢[PRAAx] Syn.subst (Syn.inst zero) seq ≐ A := by
    simp only [seq, subst_carryColumnPrefix, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift]
    exact carry_column_prefix_zero P C A p E m
  have res := monic_prefix_det_scale_of_step p D S A E m H N l seq hpc hD found hl hzero
    (fun hpc' hD' found' hq' fit hl' hP' hC' => by
      have jLt : _ ⊢[PRAAx] lt (var 0) (Syn.shift m) := lt_of_lt_of_le Prf.hyp0 (Order.shift_le hN).wk
      have live := monic_prescribed_column_prefix_live (Syn.shift p) (Syn.shift D) (Syn.shift S)
        (Syn.shift A) (Syn.shift E) (Syn.shift m) (Syn.shift H) (var 0) hpc' hD' found' jLt
        (shift_divisible_first p D S A m H N first)
      have step := monic_column_prefix_successor_det_at _ (Syn.shift D) _ (Syn.shift S) (Syn.shift A)
        (Syn.shift p) (Syn.shift E) (Syn.shift m) (var 0) (Syn.shift l) hq' hD' fit live hl'
      simp only [seq, subst_carryColumnPrefix, Syn.subst_var, Syn.repl_zero, subst_repl_shift]
      simpa only [P, C, q, hP', hC', determinantDigit] using step)
  simp only [seq, subst_carryColumnPrefix, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] at res
  exact res

/-- The cumulative power identity for the exact original selected minor. -/
theorem monic_prescribed_selected_column_prefix_det_at (p D S v W E H N l : PTm k)
    (hpc : Γ ⊢[PRAAx] le one (ap1 primeCode p)) (hD : Γ ⊢[PRAAx] le one D)
    (found : Γ ⊢[PRAAx] lt (firstMonicIrreducibleWord p D) (pw p D)) :
    let q := pw p (succ H)
    let C := monicProductWord q D (prescribedMonicWord p (succ H) D)
    let P := rawPacketFromTensor q D C S
    let A := selectedMinor P v W
    let m := order P
    (Γ ⊢[PRAAx] le N m) →
    (Γ ⊢[PRAAx] lt l (width P)) →
    (Γ ⊢[PRAAx] determinantDigit P C (carryColumnPrefix P C A p E m N) m l ≐
      rem (pw p (columnExponentSum E N) * determinantDigit P C A m l) (modulus P)) := by
  intro q C P A m hN hl
  have hp : Γ ⊢[PRAAx] le two p := (prime_of_test hpc).andE₁
  have hq := raw_packet_modulus_positive q D C S (pw_one_le (le_trans le_one_two hp) (succ H))
  have reduced : Γ ⊢[PRAAx] divisibleSourceColumn (modulus P) (width P) one (sourceColumn A m zero) m := by
    refine .orE (lt_or_le zero m) (selected_minor_source_column_reduced P v W zero hq.wk Prf.hyp0) ?_
    let Δ₀ := le m zero :: Γ
    have mZero : Δ₀ ⊢[PRAAx] m ≐ zero := le_antisymm Prf.hyp0 (zero_le m)
    refine .allI (.impI ?_)
    let i : PTm (k+1) := var 0
    let Δ := lt i (Syn.shift m) :: Δ₀.map Fm.shift
    have bound : Δ ⊢[PRAAx] lt i (Syn.shift m) := Prf.hyp0
    have z : Δ ⊢[PRAAx] Syn.shift m ≐ zero := by
      simpa only [Δ, Fm.shift, Fm.subst_eq, Syn.shift, ConciseIPRA.PTm.subst_zero] using mZero.shift.wk
    exact .botE _ (lt_irrefl zero _ (lt_of_le_of_lt (zero_le i) (lt_congr (.eqRefl i) z bound)))
  exact monic_prescribed_column_prefix_det_at p D S A E m H N l hpc hD found hN reduced hl

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthColumnPrefixDeterminant
