import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Source.HeckeColengthAverageOrbitRankSearch
import IPRADerivations.Foundations.RuntimeWordAppend
import IPRADerivations.Core.Pigeonhole
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Residue.HeckeColengthResidueRowMovement
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Residue.HeckeColengthResidueDeterminantCongruence
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Residue.HeckeColengthResidueMatrixRelation
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Residue.HeckeColengthResidueLaplace
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Source.HeckeColengthAverageComputedTrace

/-! Append one original tensor row and one original orbit column to a
literal selected minor, preserving the order of its prior coordinates. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthAverageOrbitBorder

open_ipra exports
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open LeanProofs.IPRA.Foundations.RuntimeAdjacentPermutationSwap (digit_congr)
open HeckeColengthResidueRowMovement (residue_determinant_zero_of_equal_rows)
open HeckeColengthResidueRowPair (equalResidueRows)
open LeanProofs.IPRA.Analysis.GaussianScalarDeterminantLastRowProduct (minorTable subst_minorTable minor_lookup)
open LeanProofs.IPRA.Foundations.RuntimePermutationDeletion (slot_before)
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel_zero)
open HeckeColengthResidueDeterminantCongruence (residue_determinant_matrix_congr_at)
open HeckeColengthResidueMatrixRelation (equal_residue_matrices_intro matrixEntryContext
  matrix_entry_row_bound matrix_entry_column_bound matrix_entry_hyp shiftThree)
open HeckeColengthResidueMinorSign (residueSignBit)
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.Foundations.RuntimeWordAppend (append subst_append power_positive positive_form divide_spec divide_unique
  append_bound digit_before digit_new)
open HeckeColengthAverageMomentWeight (momentProfile subst_momentProfile)
open HeckeColengthAverageOrbitGenerators (orbitGeneratorMatrix)
open HeckeColengthAverageSelectedTrace (selectOrbitMinor subst_selectOrbitMinor select_orbit_minor_at packOrbitGenerators)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthPackedProducts (productTable)
open HeckeColengthPivotMatrix (unitVector)
open HeckeColengthResidueDeterminant (residueDeterminant)
open HeckeColengthResidueLaplace (residueLastRowCofactor residueLastRowCofactorPrefix residueLastRowCofactorSum
    residue_last_row_cofactor_prefix_succ scalar_residue_last_row_laplace scalar_residue_product_coordinate)
open HeckeColengthAverageComputedTrace (orbitTraceScalarPacket orbit_trace_scalar_packet_fields
  orbit_trace_scalar_modulus_nontrivial computed_average_trace_denominator_nonzero)
open HeckeColengthAverageOrbitMinorSearch (orbitMinorRows subst_orbitMinorRows orbitMinorColumns subst_orbitMinorColumns orbitMinorSearchBound
    subst_orbitMinorSearchBound orbitMinorCandidateDet orbitMinorSearch)
open HeckeColengthAverageOrbitRankSearch (orbitRank orbit_minor_zero_above_computed_rank)
open HeckeColengthExponentWords (exponentCount subst_exponentCount)
open HeckeColengthSelectedDeterminant (residueWordVector residue_word_vector_at)
open TerminalRowMultiplicity (subst_digitRows)

set_option autoImplicit false
set_option maxHeartbeats 480000

variable {k : ℕ} {Γ : List (Fm PTm k)}

/-- The old row and column words are retained as the low digits and the
new source addresses are appended at their next radix places. -/
def orbitBorderWord (K d n w i j : PTm k) : PTm k :=
  let s := pw K d
  let u := s*exponentCount (momentProfile K d)
  let q := pw s n
  pw s (succ n) * append u n (quo w q) j + append s n (rem w q) i

ipra_subst orbitBorderWord [subst_append, subst_exponentCount, subst_momentProfile, pw, rem, quo, subst_ap2,
  PTm.subst_mul, PTm.subst_add, ConciseIPRA.PTm.subst_succ]

/-- Read the actual two sections of the new candidate and prove it is
within the existing search horizon for the next dimension. -/
theorem orbit_border_word_layout (K d n w i j : PTm k)
    (hw : Γ ⊢[PRAAx] lt w (orbitMinorSearchBound K d n))
    (hi : Γ ⊢[PRAAx] lt i (pw K d))
    (hj : Γ ⊢[PRAAx] lt j (pw K d * exponentCount (momentProfile K d))) :
    let s := pw K d
    let u := s*exponentCount (momentProfile K d)
    let q := pw s n
    let w' := orbitBorderWord K d n w i j
    Γ ⊢[PRAAx] (lt w' (orbitMinorSearchBound K d (succ n))) ⋏
      (orbitMinorRows K d (succ n) w' ≐ residueWordVector s (succ n) (append s n (rem w q) i)) ⋏
      (orbitMinorColumns K d (succ n) w' ≐ residueWordVector u (succ n) (append u n (quo w q) j)) := by
  intro s u q w'
  let oldRows := rem w q
  let oldCols := quo w q
  let rows := append s n oldRows i
  let cols := append u n oldCols j
  let q' := pw s (succ n)
  have hs : Γ ⊢[PRAAx] le one s := le_trans (Order.succ_le_succ (zero_le i)) hi
  have hq := power_positive s n hs
  have hq' := power_positive s (succ n) hs
  have rowBound : Γ ⊢[PRAAx] lt oldRows (pw s n) := (divide_spec q w hq).andE₂
  have colBound : Γ ⊢[PRAAx] lt oldCols (pw u n) := Division.quo_lt_of_lt_mul (positive_form q hq) hw
  have newRowBound := append_bound s n oldRows i rowBound hi
  have newColBound := append_bound u n oldCols j colBound hj
  have addr : Γ ⊢[PRAAx] cols*q'+rows ≐ w' := congrAdd (mul_comm _ _) (.eqRefl rows)
  have live := lt_congr addr (.eqRefl (pw u (succ n)*q')) (Order.mul_add_lt_mul newColBound newRowBound)
  have bound : Γ ⊢[PRAAx] lt w' (orbitMinorSearchBound K d (succ n)) :=
    lt_congr (.eqRefl w') (mul_comm _ _) live
  have read := divide_unique q' w' cols rows hq' (.eqRefl w') newRowBound
  have readRows : Γ ⊢[PRAAx] orbitMinorRows K d (succ n) w' ≐ residueWordVector s (succ n) rows := by
    change Γ ⊢[PRAAx] residueWordVector s (succ n) (rem w' q') ≐ residueWordVector s (succ n) rows
    ipra_congr (residueWordVector (var 0) (var 1) (var 2) : PTm 3)
      with [.eqRefl s, .eqRefl (succ n), read.andE₂]
      using [residueWordVector, subst_digitRows]
  have readCols : Γ ⊢[PRAAx] orbitMinorColumns K d (succ n) w' ≐ residueWordVector u (succ n) cols := by
    change Γ ⊢[PRAAx] residueWordVector u (succ n) (quo w' q') ≐ residueWordVector u (succ n) cols
    ipra_congr (residueWordVector (var 0) (var 1) (var 2) : PTm 3)
      with [.eqRefl u, .eqRefl (succ n), read.andE₁]
      using [residueWordVector, subst_digitRows]
  exact .andI bound (.andI readRows readCols)

/-- All original row and column addresses are unchanged in the actual
inflated candidate, in their original positions. -/
theorem orbit_border_prefix_at (K d n w i j l : PTm k)
    (hw : Γ ⊢[PRAAx] lt w (orbitMinorSearchBound K d n))
    (hi : Γ ⊢[PRAAx] lt i (pw K d))
    (hj : Γ ⊢[PRAAx] lt j (pw K d * exponentCount (momentProfile K d)))
    (hl : Γ ⊢[PRAAx] lt l n) :
    let w' := orbitBorderWord K d n w i j
    Γ ⊢[PRAAx] (entry (orbitMinorRows K d (succ n) w') l ≐ entry (orbitMinorRows K d n w) l) ⋏
      (entry (orbitMinorColumns K d (succ n) w') l ≐ entry (orbitMinorColumns K d n w) l) := by
  intro w'
  let s := pw K d
  let u := s*exponentCount (momentProfile K d)
  let q := pw s n
  have read := orbit_border_word_layout K d n w i j hw hi hj
  have live := lt_of_lt_of_le hl (le_succ_self n)
  have hs : Γ ⊢[PRAAx] le one s := le_trans (Order.succ_le_succ (zero_le i)) hi
  have hu : Γ ⊢[PRAAx] le one u := le_trans (Order.succ_le_succ (zero_le j)) hj
  refine .andI ((entry_congr read.andE₂.andE₁ (.eqRefl l)).eqTrans ?_)
    ((entry_congr read.andE₂.andE₂ (.eqRefl l)).eqTrans ?_)
  · exact (residue_word_vector_at s (succ n) (append s n (rem w q) i) l live).eqTrans
      ((digit_before s n (rem w q) i l hs hl).eqTrans (residue_word_vector_at s n (rem w q) l hl).eqSymm)
  · exact (residue_word_vector_at u (succ n) (append u n (quo w q) j) l live).eqTrans
      ((digit_before u n (quo w q) j l hu hl).eqTrans (residue_word_vector_at u n (quo w q) l hl).eqSymm)

/-- The final row and column decode to precisely the appended source
addresses. -/
theorem orbit_border_last_at (K d n w i j : PTm k)
    (hw : Γ ⊢[PRAAx] lt w (orbitMinorSearchBound K d n))
    (hi : Γ ⊢[PRAAx] lt i (pw K d))
    (hj : Γ ⊢[PRAAx] lt j (pw K d * exponentCount (momentProfile K d))) :
    let w' := orbitBorderWord K d n w i j
    Γ ⊢[PRAAx] (entry (orbitMinorRows K d (succ n) w') n ≐ i) ⋏
      (entry (orbitMinorColumns K d (succ n) w') n ≐ j) := by
  intro w'
  let s := pw K d
  let u := s*exponentCount (momentProfile K d)
  let q := pw s n
  have read := orbit_border_word_layout K d n w i j hw hi hj
  have live : Γ ⊢[PRAAx] lt n (succ n) := Order.lt_succ_of_le (le_refl n)
  have hs : Γ ⊢[PRAAx] le one s := le_trans (Order.succ_le_succ (zero_le i)) hi
  have hu : Γ ⊢[PRAAx] le one u := le_trans (Order.succ_le_succ (zero_le j)) hj
  have hq := power_positive s n hs
  have rowBound : Γ ⊢[PRAAx] lt (rem w q) (pw s n) := (divide_spec q w hq).andE₂
  have colBound : Γ ⊢[PRAAx] lt (quo w q) (pw u n) := Division.quo_lt_of_lt_mul (positive_form q hq) hw
  refine .andI ((entry_congr read.andE₂.andE₁ (.eqRefl n)).eqTrans ?_)
    ((entry_congr read.andE₂.andE₂ (.eqRefl n)).eqTrans ?_)
  · exact (residue_word_vector_at s (succ n) (append s n (rem w q) i) n live).eqTrans
      (digit_new s n (rem w q) i hs rowBound hi)
  · exact (residue_word_vector_at u (succ n) (append u n (quo w q) j) n live).eqTrans
      (digit_new u n (quo w q) j hu colBound hj)

/-- Below the ambient dimension the added border of the actual
rank-selected orbit minor has zero determinant at its working precision. -/
theorem orbit_border_determinant_zero (R T K d a r t B w i j : PTm k)
    (hi : Γ ⊢[PRAAx] lt i (pw K d))
    (hj : Γ ⊢[PRAAx] lt j (pw K d * exponentCount (momentProfile K d))) :
    let n := orbitRank R T K d a r t B
    (Γ ⊢[PRAAx] lt w (orbitMinorSearchBound K d n)) → (Γ ⊢[PRAAx] lt n B) →
    (Γ ⊢[PRAAx] orbitMinorCandidateDet R T K d a r t (succ n) (orbitBorderWord K d n w i j) ≐ zero) := by
  intro n hw hn
  exact orbit_minor_zero_above_computed_rank R T K d a r t B (succ n) (orbitBorderWord K d n w i j)
    (Order.lt_succ_of_le (le_refl n)) hn (orbit_border_word_layout K d n w i j hw hi hj).andE₁

/-- Select the packed source rows and columns addressed by an orbit
candidate. Its determinant digit zero is the value used by the search. -/
def orbitMinorTable (G K d n w : PTm k) : PTm k :=
  selectOrbitMinor G (orbitMinorRows K d n w) (orbitMinorColumns K d n w) n

ipra_subst orbitMinorTable [subst_selectOrbitMinor, subst_orbitMinorRows, subst_orbitMinorColumns]

/-- The retained block of the enlarged minor reads the old minor at
every live row and column. -/
theorem orbit_border_old_block_at (G K d n w i j x y : PTm k)
    (hw : Γ ⊢[PRAAx] lt w (orbitMinorSearchBound K d n))
    (hi : Γ ⊢[PRAAx] lt i (pw K d))
    (hj : Γ ⊢[PRAAx] lt j (pw K d * exponentCount (momentProfile K d)))
    (hx : Γ ⊢[PRAAx] lt x n) (hy : Γ ⊢[PRAAx] lt y n) :
    let w' := orbitBorderWord K d n w i j
    Γ ⊢[PRAAx] cell (orbitMinorTable G K d (succ n) w') x y ≐ cell (orbitMinorTable G K d n w) x y := by
  intro w'
  let rows := orbitMinorRows K d n w
  let cols := orbitMinorColumns K d n w
  let rows' := orbitMinorRows K d (succ n) w'
  let cols' := orbitMinorColumns K d (succ n) w'
  have oldRow := (orbit_border_prefix_at K d n w i j x hw hi hj hx).andE₁
  have oldCol := (orbit_border_prefix_at K d n w i j y hw hi hj hy).andE₂
  have read := select_orbit_minor_at G rows' cols' (succ n) x y
    (lt_of_lt_of_le hx (le_succ_self n)) (lt_of_lt_of_le hy (le_succ_self n))
  exact read.eqTrans ((entry_congr (entry_congr (.eqRefl G) oldRow) oldCol).eqTrans
    (select_orbit_minor_at G rows cols n x y hx hy).eqSymm)

/-- The last column reads the appended generator at each retained row,
and the last row reads the appended tensor row at each retained column. -/
theorem orbit_border_edges_at (G K d n w i j l : PTm k)
    (hw : Γ ⊢[PRAAx] lt w (orbitMinorSearchBound K d n))
    (hi : Γ ⊢[PRAAx] lt i (pw K d))
    (hj : Γ ⊢[PRAAx] lt j (pw K d * exponentCount (momentProfile K d)))
    (hl : Γ ⊢[PRAAx] lt l n) :
    let w' := orbitBorderWord K d n w i j
    let A := orbitMinorTable G K d (succ n) w'
    Γ ⊢[PRAAx] (cell A l n ≐ cell G (entry (orbitMinorRows K d n w) l) j) ⋏
      (cell A n l ≐ cell G i (entry (orbitMinorColumns K d n w) l)) := by
  intro w' A
  let rows' := orbitMinorRows K d (succ n) w'
  let cols' := orbitMinorColumns K d (succ n) w'
  have old := orbit_border_prefix_at K d n w i j l hw hi hj hl
  have last := orbit_border_last_at K d n w i j hw hi hj
  have live := lt_of_lt_of_le hl (le_succ_self n)
  have lastLive : Γ ⊢[PRAAx] lt n (succ n) := Order.lt_succ_of_le (le_refl n)
  exact .andI
    ((select_orbit_minor_at G rows' cols' (succ n) l n live lastLive).eqTrans
      (entry_congr (entry_congr (.eqRefl G) old.andE₁) last.andE₂))
    ((select_orbit_minor_at G rows' cols' (succ n) n l lastLive live).eqTrans
      (entry_congr (entry_congr (.eqRefl G) last.andE₁) old.andE₂))

/-- The packed source cell at the two appended addresses is the corner
of the bordered minor whose determinant vanishes at the searched rank. -/
theorem orbit_rank_border_corner_and_det (R T K d a r t B w i j : PTm k)
    (hi : Γ ⊢[PRAAx] lt i (pw K d))
    (hj : Γ ⊢[PRAAx] lt j (pw K d * exponentCount (momentProfile K d))) :
    let n := orbitRank R T K d a r t B
    let w' := orbitBorderWord K d n w i j
    let G := packOrbitGenerators R (orbitGeneratorMatrix K d a r t) (pw K d)
      (pw K d * exponentCount (momentProfile K d))
    let A := orbitMinorTable G K d (succ n) w'
    (Γ ⊢[PRAAx] lt w (orbitMinorSearchBound K d n)) → (Γ ⊢[PRAAx] lt n B) →
    (Γ ⊢[PRAAx] (cell A n n ≐ cell G i j) ⋏
      (entry (residueDeterminant (modulus R) (productTable R T) (width R) (unitVector R) A (succ n)) zero ≐ zero)) := by
  intro n w' G A hw hn
  let rows' := orbitMinorRows K d (succ n) w'
  let cols' := orbitMinorColumns K d (succ n) w'
  have last := orbit_border_last_at K d n w i j hw hi hj
  have live : Γ ⊢[PRAAx] lt n (succ n) := Order.lt_succ_of_le (le_refl n)
  exact .andI
    ((select_orbit_minor_at G rows' cols' (succ n) n n live live).eqTrans
      (entry_congr (entry_congr (.eqRefl G) last.andE₁) last.andE₂))
    (orbit_border_determinant_zero R T K d a r t B w i j hi hj hw hn)

/-- Deleting the appended column and last row recovers the live
entries of the exact previous minor, with its determinant unchanged. -/
theorem orbit_border_last_minor_det_at (q T D U G K d n w i j l : PTm k)
    (hq : Γ ⊢[PRAAx] le one q) (hl : Γ ⊢[PRAAx] lt l D)
    (hw : Γ ⊢[PRAAx] lt w (orbitMinorSearchBound K d n))
    (hi : Γ ⊢[PRAAx] lt i (pw K d))
    (hj : Γ ⊢[PRAAx] lt j (pw K d * exponentCount (momentProfile K d))) :
    let old := orbitMinorTable G K d n w
    let big := orbitMinorTable G K d (succ n) (orbitBorderWord K d n w i j)
    Γ ⊢[PRAAx] entry (residueDeterminant q T D U (minorTable big n n) n) l ≐
      entry (residueDeterminant q T D U old n) l := by
  intro old big
  refine residue_determinant_matrix_congr_at q T D U (minorTable big n n) old n l hq hl ?_
  refine equal_residue_matrices_intro q D n (minorTable big n n) old ?_
  let Δ := matrixEntryContext D n Γ
  let q' := shiftThree q
  let G' := shiftThree G
  let K' := shiftThree K
  let d' := shiftThree d
  let n' := shiftThree n
  let w₀ := shiftThree w
  let i' := shiftThree i
  let j' := shiftThree j
  let x : PTm (k+3) := var 2
  let y : PTm (k+3) := var 1
  let z : PTm (k+3) := var 0
  let big' := orbitMinorTable G' K' d' (succ n') (orbitBorderWord K' d' n' w₀ i' j')
  have hx : Δ ⊢[PRAAx] lt x n' := matrix_entry_row_bound D n
  have hy : Δ ⊢[PRAAx] lt y n' := matrix_entry_column_bound D n
  have hw' : Δ ⊢[PRAAx] lt w₀ (orbitMinorSearchBound K' d' n') := by
    simpa only [Δ, K', d', n', w₀, shiftThree, Syn.shift, Fm.shift, subst_lt, subst_orbitMinorSearchBound] using
      matrix_entry_hyp D n hw
  have hi' : Δ ⊢[PRAAx] lt i' (pw K' d') := by
    simpa only [Δ, K', d', i', shiftThree, Syn.shift, Fm.shift, subst_lt, pw, subst_ap2] using
      matrix_entry_hyp D n hi
  have hj' : Δ ⊢[PRAAx] lt j' (pw K' d' * exponentCount (momentProfile K' d')) := by
    simpa only [Δ, K', d', j', shiftThree, Syn.shift, Fm.shift, subst_lt, pw, subst_ap2, PTm.subst_mul,
      subst_exponentCount, subst_momentProfile] using matrix_entry_hyp D n hj
  have cellRead := (minor_lookup big' n' n' x y hx hy).eqTrans
    (entry_congr (entry_congr (.eqRefl big') (.eqRefl x)) (slot_before n' y hy))
  have same := cellRead.eqTrans (orbit_border_old_block_at G' K' d' n' w₀ i' j' x y hw' hi' hj' hx hy)
  simpa only [old, big, Δ, big', q', G', K', d', n', w₀, i', j', x, y, z, shiftThree, Syn.shift, rem,
    subst_minorTable, subst_orbitMinorTable, subst_orbitBorderWord, ConciseIPRA.PTm.subst_succ] using
    (congrAp2 remF (entry_congr same (.eqRefl z)) (.eqRefl q'))

private def rowLabelBody : PTm 2 := digit (fstT (var 1)) (sndT (var 1)) (var 0)

private theorem row_label_body_at (s word i : PTm k) :
    Γ ⊢[PRAAx] inst2 rowLabelBody i (pairT s word) ≐ digit s word i := by
  simp only [rowLabelBody, inst2, subst_digit, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  exact digit_congr (fst_pair s word) (snd_pair s word) (.eqRefl i)

private theorem row_label_range (s word : PTm k) (hS : Γ ⊢[PRAAx] le one s) :
    Γ ⊢[PRAAx] Permutation.rangeAll rowLabelBody s (pairT s word) := by
  refine .allI ?_
  let s' := Syn.shift s
  let w' := Syn.shift word
  let i : PTm (k+1) := var 0
  have live : Γ.map Fm.shift ⊢[PRAAx] le one s' := Order.shift_one_le hS
  have reduced : Γ.map Fm.shift ⊢[PRAAx] lt (digit s' w' i) s' :=
    (divide_spec s' (quo w' (pw s' i)) live).andE₂
  have read := row_label_body_at (Γ := Γ.map Fm.shift) s' w' i
  simpa only [s', w', i, Syn.shift, subst_pairT] using lt_congr read.eqSymm (.eqRefl s') reduced

/-- Every candidate larger than the ambient tensor row count repeats
a decoded source row and has zero determinant at the actual modulus. -/
theorem orbit_minor_det_zero_above_rows (R T K d a r t n w : PTm k)
    (hq : Γ ⊢[PRAAx] le one (modulus R)) (hD : Γ ⊢[PRAAx] lt zero (width R))
    (hS : Γ ⊢[PRAAx] le one (pw K d))
    (large : Γ ⊢[PRAAx] lt (pw K d) n) :
    Γ ⊢[PRAAx] orbitMinorCandidateDet R T K d a r t n w ≐ zero := by
  let s := pw K d
  let u := s * exponentCount (momentProfile K d)
  let word := rem w (pw s n)
  let data := pairT s word
  let i := Pigeonhole.phpI rowLabelBody s data
  let j := Pigeonhole.phpJ rowLabelBody s data
  let rows := orbitMinorRows K d n w
  let cols := orbitMinorColumns K d n w
  let G := packOrbitGenerators R (orbitGeneratorMatrix K d a r t) s u
  let A := orbitMinorTable G K d n w
  have same := Pigeonhole.pigeonhole (row_label_range s word hS)
  have hj : Γ ⊢[PRAAx] lt j n := lt_of_le_of_lt same.andE₂.andE₁ large
  have hi : Γ ⊢[PRAAx] lt i n := lt_of_le_of_lt (le_of_lt same.andE₁) hj
  have rowAddress : Γ ⊢[PRAAx] entry rows i ≐ entry rows j :=
    (residue_word_vector_at s n word i hi).eqTrans
      (((row_label_body_at s word i).eqSymm.eqTrans same.andE₂.andE₂).eqTrans
        ((row_label_body_at s word j).eqTrans (residue_word_vector_at s n word j hj).eqSymm))
  refine residue_determinant_zero_of_equal_rows (modulus R) (productTable R T) (width R)
    (unitVector R) A n i j zero hq hD hi hj (Common.ne_of_lt same.andE₁) (.allI (.impI ?_))
  let c : PTm (k+1) := var 0
  let n' := Syn.shift n
  let Δ := lt c n' :: Γ.map Fm.shift
  let i' := Syn.shift i
  let j' := Syn.shift j
  let rows' := Syn.shift rows
  let cols' := Syn.shift cols
  let G' := Syn.shift G
  have hi' : Δ ⊢[PRAAx] lt i' n' := (Order.shift_lt hi).wk
  have hj' : Δ ⊢[PRAAx] lt j' n' := (Order.shift_lt hj).wk
  have sameRows : Δ ⊢[PRAAx] entry rows' i' ≐ entry rows' j' := by
    simpa only [Δ, i', j', rows', Fm.shift, Fm.subst_eq, Syn.shift,
      LeanProofs.IPRA.Foundations.MasterCertificate.subst_entry] using rowAddress.shift.wk
  have readI := select_orbit_minor_at G' rows' cols' n' i' c hi' Prf.hyp0
  have readJ := select_orbit_minor_at G' rows' cols' n' j' c hj' Prf.hyp0
  have value := readI.eqTrans ((entry_congr (entry_congr (.eqRefl G') sameRows) (.eqRefl (entry cols' c))).eqTrans readJ.eqSymm)
  simpa only [A, orbitMinorTable, Δ, n', i', j', rows', cols', G', rows, cols, c, Syn.shift,
    subst_selectOrbitMinor] using value

/-- The actual rank-selected border still vanishes when its rank
equals the ambient number of tensor rows. -/
theorem orbit_rank_border_corner_and_det_all_rows (R T K d a r t w i j : PTm k)
    (hq : Γ ⊢[PRAAx] le one (modulus R)) (hD : Γ ⊢[PRAAx] lt zero (width R))
    (hi : Γ ⊢[PRAAx] lt i (pw K d))
    (hj : Γ ⊢[PRAAx] lt j (pw K d * exponentCount (momentProfile K d))) :
    let n := orbitRank R T K d a r t (pw K d)
    let w' := orbitBorderWord K d n w i j
    let G := packOrbitGenerators R (orbitGeneratorMatrix K d a r t) (pw K d)
      (pw K d * exponentCount (momentProfile K d))
    let A := orbitMinorTable G K d (succ n) w'
    (Γ ⊢[PRAAx] lt w (orbitMinorSearchBound K d n)) →
    (Γ ⊢[PRAAx] (cell A n n ≐ cell G i j) ⋏
      (entry (residueDeterminant (modulus R) (productTable R T) (width R) (unitVector R) A (succ n)) zero ≐ zero)) := by
  intro n w' G A hw
  let s := pw K d
  have bounded : Γ ⊢[PRAAx] le n s := Common.monus_le_self s _
  refine .orE (lt_or_eq_of_le bounded) ?_ ?_
  · exact orbit_rank_border_corner_and_det R T K d a r t s w i j hi.wk hj.wk hw.wk Prf.hyp0
  · let Δ := (n ≐ s) :: Γ
    let rows' := orbitMinorRows K d (succ n) w'
    let cols' := orbitMinorColumns K d (succ n) w'
    have last := orbit_border_last_at (Γ := Δ) K d n w i j hw.wk hi.wk hj.wk
    have live : Δ ⊢[PRAAx] lt n (succ n) := Order.lt_succ_of_le (le_refl n)
    have corner := (select_orbit_minor_at G rows' cols' (succ n) n n live live).eqTrans
      (entry_congr (entry_congr (.eqRefl G) last.andE₁) last.andE₂)
    have hS : Δ ⊢[PRAAx] le one s := le_trans (Order.succ_le_succ (zero_le i)) hi.wk
    have exceeds : Δ ⊢[PRAAx] lt s (succ n) := lt_congr Prf.hyp0 (.eqRefl _) live
    exact .andI corner (orbit_minor_det_zero_above_rows R T K d a r t (succ n) w' hq.wk hD.wk hS exceeds)

/-- The exact signed sum of last-row cofactors of every bordered
trace-search minor vanishes at every selected rank. The selection,
cofactor tables, and modulus are those used by the original program. -/
theorem computed_average_trace_border_cofactors_zero_all_rows (p K d a r t c i j : PTm k)
    (hp : Γ ⊢[PRAAx] prime p)
    (hi : Γ ⊢[PRAAx] lt i (pw K d))
    (hj : Γ ⊢[PRAAx] lt j (pw K d * exponentCount (momentProfile K d))) :
    let R := orbitTraceScalarPacket p K d c
    let n := orbitRank R one K d a r t (pw K d)
    let w := orbitMinorSearch R one K d a r t n
    let w' := orbitBorderWord K d n w i j
    let G := packOrbitGenerators R (orbitGeneratorMatrix K d a r t) (pw K d)
      (pw K d * exponentCount (momentProfile K d))
    let A := orbitMinorTable G K d (succ n) w'
    Γ ⊢[PRAAx] rem (residueLastRowCofactorSum (modulus R) (productTable R one) (width R)
      (unitVector R) A n zero) (modulus R) ≐ zero := by
  intro R n w w' G A
  have fields := orbit_trace_scalar_packet_fields (Γ := Γ) p K d c
  have modulusBound : Γ ⊢[PRAAx] le two (modulus R) := orbit_trace_scalar_modulus_nontrivial p K d c hp
  have selected := computed_average_trace_denominator_nonzero p K d a r t c hp
  have live : Γ ⊢[PRAAx] lt zero (width R) :=
    lt_congr (.eqRefl _) fields.andE₂.andE₁.eqSymm (Order.lt_succ_of_le (le_refl zero))
  have vanish := (orbit_rank_border_corner_and_det_all_rows R one K d a r t w i j
    (le_trans le_one_two modulusBound) live hi hj selected.andE₁).andE₂
  exact (scalar_residue_last_row_laplace R (unitVector R) A n modulusBound fields.andE₂.andE₁).eqSymm.eqTrans vanish

/-- The exact signed sum of last-row cofactors of every bordered
trace-search minor vanishes below the ambient row count. The selection,
cofactor tables, and modulus are those used by the original program. -/
theorem computed_average_trace_border_cofactors_zero (p K d a r t c i j : PTm k)
    (hp : Γ ⊢[PRAAx] prime p)
    (hi : Γ ⊢[PRAAx] lt i (pw K d))
    (hj : Γ ⊢[PRAAx] lt j (pw K d * exponentCount (momentProfile K d))) :
    let R := orbitTraceScalarPacket p K d c
    let n := orbitRank R one K d a r t (pw K d)
    let w := orbitMinorSearch R one K d a r t n
    let w' := orbitBorderWord K d n w i j
    let G := packOrbitGenerators R (orbitGeneratorMatrix K d a r t) (pw K d)
      (pw K d * exponentCount (momentProfile K d))
    let A := orbitMinorTable G K d (succ n) w'
    (Γ ⊢[PRAAx] lt n (pw K d)) →
    (Γ ⊢[PRAAx] rem (residueLastRowCofactorSum (modulus R) (productTable R one) (width R)
      (unitVector R) A n zero) (modulus R) ≐ zero) := by
  intro R n w w' G A _
  exact computed_average_trace_border_cofactors_zero_all_rows p K d a r t c i j hp hi hj

/-- Isolate the old generator determinant in the vanishing border.
The other summands are the exact ordered column-deleted cofactors. -/
theorem computed_average_trace_bordered_column_relation_all_rows (p K d a r t c i j : PTm k)
    (hp : Γ ⊢[PRAAx] prime p)
    (hi : Γ ⊢[PRAAx] lt i (pw K d))
    (hj : Γ ⊢[PRAAx] lt j (pw K d * exponentCount (momentProfile K d))) :
    let R := orbitTraceScalarPacket p K d c
    let q := modulus R
    let D := width R
    let T := productTable R one
    let U := unitVector R
    let n := orbitRank R one K d a r t (pw K d)
    let w := orbitMinorSearch R one K d a r t n
    let w' := orbitBorderWord K d n w i j
    let G := packOrbitGenerators R (orbitGeneratorMatrix K d a r t) (pw K d)
      (pw K d * exponentCount (momentProfile K d))
    let A := orbitMinorTable G K d (succ n) w'
    let det := orbitMinorCandidateDet R one K d a r t n w
    Γ ⊢[PRAAx] rem (residueLastRowCofactorPrefix q T D U A n zero n +
      entry (cell G i j) zero * det) q ≐ zero := by
  intro R q D T U n w w' G A det
  let earlier := residueLastRowCofactorPrefix q T D U A n zero n
  let minor := residueDeterminant q T D U (minorTable A n n) n
  have fields := orbit_trace_scalar_packet_fields (Γ := Γ) p K d c
  have q2 : Γ ⊢[PRAAx] le two q := orbit_trace_scalar_modulus_nontrivial p K d c hp
  have q1 := le_trans le_one_two q2
  have pos := Common.pos_of_one_le q1
  have live : Γ ⊢[PRAAx] lt zero D :=
    lt_congr (.eqRefl _) fields.andE₂.andE₁.eqSymm (Order.lt_succ_of_le (le_refl zero))
  have selected := computed_average_trace_denominator_nonzero p K d a r t c hp
  have corner := (orbit_rank_border_corner_and_det_all_rows R one K d a r t w i j q1 live hi hj
    selected.andE₁).andE₁
  have lower : Γ ⊢[PRAAx] entry minor zero ≐ det :=
    orbit_border_last_minor_det_at q T D U G K d n w i j zero q1 live selected.andE₁ hi hj
  have signZero : Γ ⊢[PRAAx] par (n+n) ≐ zero :=
    (congrAp1 parF (by ipra_ring : Γ ⊢[PRAAx] n+n ≐ two*n)).eqTrans (par_double n)
  have signOne : Γ ⊢[PRAAx] residueSignBit q (par (n+n)) ≐ one := sel_zero signZero
  have read := scalar_residue_product_coordinate R (cell A n n) minor q2 fields.andE₂.andE₁
  have multiply := congrMul (entry_congr corner (.eqRefl zero)) lower
  have cofactor : Γ ⊢[PRAAx] residueLastRowCofactor q T D U A n zero n ≐
      rem (entry (cell G i j) zero * det) q :=
    (congrMul signOne read).eqTrans ((one_mul _).eqTrans (congrAp2 remF multiply (.eqRefl q)))
  have split : Γ ⊢[PRAAx] residueLastRowCofactorSum q T D U A n zero ≐
      earlier + rem (entry (cell G i j) zero * det) q :=
    (residue_last_row_cofactor_prefix_succ q T D U A n zero n).eqTrans (congrAdd (.eqRefl earlier) cofactor)
  have normalize := rem_add_congr pos (.eqRefl (rem earlier q)) (rem_rem' (entry (cell G i j) zero * det) pos)
  exact normalize.eqSymm.eqTrans ((congrAp2 remF split.eqSymm (.eqRefl q)).eqTrans
    (computed_average_trace_border_cofactors_zero_all_rows p K d a r t c i j hp hi hj))

/-- Isolate the old generator determinant in the vanishing border.
The other summands are the exact ordered column-deleted cofactors. -/
theorem computed_average_trace_bordered_column_relation (p K d a r t c i j : PTm k)
    (hp : Γ ⊢[PRAAx] prime p)
    (hi : Γ ⊢[PRAAx] lt i (pw K d))
    (hj : Γ ⊢[PRAAx] lt j (pw K d * exponentCount (momentProfile K d))) :
    let R := orbitTraceScalarPacket p K d c
    let q := modulus R
    let D := width R
    let T := productTable R one
    let U := unitVector R
    let n := orbitRank R one K d a r t (pw K d)
    let w := orbitMinorSearch R one K d a r t n
    let w' := orbitBorderWord K d n w i j
    let G := packOrbitGenerators R (orbitGeneratorMatrix K d a r t) (pw K d)
      (pw K d * exponentCount (momentProfile K d))
    let A := orbitMinorTable G K d (succ n) w'
    let det := orbitMinorCandidateDet R one K d a r t n w
    (Γ ⊢[PRAAx] lt n (pw K d)) →
    (Γ ⊢[PRAAx] rem (residueLastRowCofactorPrefix q T D U A n zero n +
      entry (cell G i j) zero * det) q ≐ zero) := by
  intro R q D T U n w w' G A det _
  exact computed_average_trace_bordered_column_relation_all_rows p K d a r t c i j hp hi hj


end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthAverageOrbitBorder
