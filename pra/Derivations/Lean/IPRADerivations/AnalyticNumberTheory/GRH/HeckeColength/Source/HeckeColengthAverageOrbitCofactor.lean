import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Residue.HeckeColengthResidueColumnMovement
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Source.HeckeColengthAverageTraceNumerator
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Source.HeckeColengthAverageOrbitBorder

/-! Identify the ordered cofactors of a scalar border with Cramer replacements. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthAverageOrbitCofactor

open_ipra exports
open LeanProofs.IPRA.Foundations.RuntimeWordAppend (positive_form)
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell subst_cell)
open LeanProofs.IPRA.Analysis.GaussianRationalFiberVandermonde (table subst_table table_lookup)
open LeanProofs.IPRA.Analysis.GaussianScalarDeterminantLastRowProduct (minorTable subst_minorTable minor_lookup)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.ChineseRemainder (rem_of_balanced_add)
open HeckeColengthAverageMomentWeight (momentProfile)
open HeckeColengthAverageOrbitGenerators (orbitGeneratorMatrix)
open HeckeColengthAverageOrbitRankSearch (orbitRank)
open HeckeColengthAverageOrbitMinorSearch (orbitMinorSearch orbitMinorCandidateDet)
open HeckeColengthAverageOrbitBorder (orbitBorderWord orbitMinorTable computed_average_trace_bordered_column_relation_all_rows)
open HeckeColengthAverageComputedTrace (orbitTraceScalarPacket orbit_trace_scalar_packet_fields orbit_trace_scalar_modulus_nontrivial)
open HeckeColengthAverageSelectedTrace (packOrbitGenerators)
open HeckeColengthExponentWords (exponentCount)
open HeckeColengthPivotMatrix (unitVector)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.Foundations.RuntimePermutationDeletion (slot_before slot_after)
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel_one sel_zero)
open HeckeColengthAverageTraceNumerator (replaceActionColumn subst_replaceActionColumn replace_action_column_at)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthPackedProducts (productTable subst_productTable)
open HeckeColengthResidueColumnMovement
  (moveResidueColumn subst_moveResidueColumn move_residue_column_at movedColumnAddress
    subst_movedColumnAddress moved_column_address_before moved_column_address_middle moved_column_address_last
    scalar_residue_column_movement_sign)
open HeckeColengthResidueAlgebra (productVector)
open HeckeColengthResidueLaplace (residueLastRowCofactor residueLastRowCofactorPrefix
  residue_cofactor_prefix_scale scalar_residue_product_coordinate)
open HeckeColengthResidueDeterminant (residueDeterminant subst_residueDeterminant)
open HeckeColengthResidueDeterminantCongruence (residue_determinant_matrix_congr_at)
open HeckeColengthResidueMatrixRelation (equal_residue_matrices_intro matrixEntryContext
  matrix_entry_row_bound matrix_entry_column_bound matrix_entry_hyp shiftThree)
open HeckeColengthResidueMinorSign (residueSignBit residue_sign_nested)

set_option autoImplicit false
set_option maxHeartbeats 650000

variable {k : ℕ} {Γ : List (Fm PTm k)}

private def rightColumnBody : PTm 3 := cell (fstT (var 2)) (var 0) (sndT (var 2))

private def borderRightColumn (A n : PTm k) : PTm k := table rightColumnBody n n (pairT A n)
ipra_subst borderRightColumn [subst_table, subst_pairT]

private theorem border_right_column_at (A n i j : PTm k)
    (hi : Γ ⊢[PRAAx] lt i n) (hj : Γ ⊢[PRAAx] lt j n) :
    Γ ⊢[PRAAx] cell (borderRightColumn A n) i j ≐ cell A i n := by
  refine (table_lookup rightColumnBody n n (pairT A n) i j hi hj).eqTrans ?_
  simp only [rightColumnBody, subst_cell, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_two]
  exact entry_congr (entry_congr (fst_pair A n) (.eqRefl i)) (snd_pair A n)

/-- Replace one original column of the top-left block by the appended
column of the same bordered matrix. -/
def borderedCramerReplacement (A n j : PTm k) : PTm k :=
  replaceActionColumn (minorTable A n n) (borderRightColumn A n) n j

ipra_subst borderedCramerReplacement [subst_replaceActionColumn, subst_minorTable, subst_borderRightColumn]

private theorem replace_off_column (A n j i c : PTm k)
    (hi : Γ ⊢[PRAAx] lt i n) (hc : Γ ⊢[PRAAx] lt c n) (hne : Γ ⊢[PRAAx] neg (c ≐ j)) :
    Γ ⊢[PRAAx] cell (borderedCramerReplacement A n j) i c ≐ cell A i c := by
  exact (replace_action_column_at (minorTable A n n) (borderRightColumn A n) n j i c hi hc).eqTrans
    ((sel_zero (eqb_of_ne hne)).eqTrans ((minor_lookup A n n i c hi hc).eqTrans
      (entry_congr (entry_congr (.eqRefl A) (.eqRefl i)) (slot_before n c hc))))

private theorem replace_at_column (A n j i : PTm k)
    (hi : Γ ⊢[PRAAx] lt i n) (hj : Γ ⊢[PRAAx] lt j n) :
    Γ ⊢[PRAAx] cell (borderedCramerReplacement A n j) i j ≐ cell A i n := by
  exact (replace_action_column_at (minorTable A n n) (borderRightColumn A n) n j i j hi hj).eqTrans
    ((sel_one (eqb_of_eq (.eqRefl j))).eqTrans (border_right_column_at A n i j hi hj))

private theorem shifted_replacement_cell (A n j i c : PTm k)
    (hi : Γ ⊢[PRAAx] lt i n) (hc : Γ ⊢[PRAAx] lt c n) (hj : Γ ⊢[PRAAx] lt j n) :
    let last := pred n
    Γ ⊢[PRAAx] cell (borderedCramerReplacement A n j) i (movedColumnAddress j last c) ≐
      cell (minorTable A n j) i c := by
  intro last
  let X := borderedCramerReplacement A n j
  have nSucc := positive_form n (le_trans (Order.succ_le_succ (zero_le j)) hj)
  have jBound : Γ ⊢[PRAAx] le j last := Order.le_of_lt_succ (lt_congr (.eqRefl j) nSucc hj)
  have cBound := lt_congr (.eqRefl c) nSucc hc
  have minor := minor_lookup A n j i c hi hc
  refine .orE (lt_or_le c j) ?_ ?_
  · let Δ := lt c j :: Γ
    have before : Δ ⊢[PRAAx] lt c j := Prf.hyp0
    have move := moved_column_address_before j last c jBound.wk before
    have repl := replace_off_column A n j i c hi.wk hc.wk (Common.ne_of_lt before)
    have kept := minor.wk.eqTrans (entry_congr (entry_congr (.eqRefl A) (.eqRefl i)) (slot_before j c before))
    exact (entry_congr (entry_congr (.eqRefl X) (.eqRefl i)) move).eqTrans (repl.eqTrans kept.eqSymm)
  · refine .orE (Order.lt_succ_cases cBound.wk) ?_ ?_
    · let Δ := lt c last :: le j c :: Γ
      have inside : Δ ⊢[PRAAx] lt c last := Prf.hyp0
      have earlier : Δ ⊢[PRAAx] le j c := Prf.hyp1
      have move := moved_column_address_middle j last c earlier inside
      have live : Δ ⊢[PRAAx] lt (succ c) n := lt_congr (.eqRefl _) nSucc.eqSymm.wk.wk (Order.succ_le_succ inside)
      have neq := Order.ne_symm (Common.ne_of_lt (Order.lt_succ_of_le earlier))
      have repl := replace_off_column A n j i (succ c) hi.wk.wk live neq
      have kept := minor.wk.wk.eqTrans
        (entry_congr (entry_congr (.eqRefl A) (.eqRefl i)) (slot_after j c earlier))
      exact (entry_congr (entry_congr (.eqRefl X) (.eqRefl i)) move).eqTrans (repl.eqTrans kept.eqSymm)
    · let Δ := (c ≐ last) :: le j c :: Γ
      have here : Δ ⊢[PRAAx] c ≐ last := Prf.hyp0
      have move := moved_column_address_last j last c here
      have repl := replace_at_column (Γ := Δ) A n j i hi.wk.wk hj.wk.wk
      have slotRead := (slot_after j c (Prf.hyp1 : Δ ⊢[PRAAx] le j c)).eqTrans
        ((congrSucc here).eqTrans nSucc.eqSymm.wk.wk)
      have kept := minor.wk.wk.eqTrans (entry_congr (entry_congr (.eqRefl A) (.eqRefl i)) slotRead)
      exact (entry_congr (entry_congr (.eqRefl X) (.eqRefl i)) move).eqTrans (repl.eqTrans kept.eqSymm)

private theorem ordered_minor_movement (R U A n j : PTm k)
    (hq : Γ ⊢[PRAAx] le one (modulus R)) (hD : Γ ⊢[PRAAx] width R ≐ one)
    (hj : Γ ⊢[PRAAx] lt j n) :
    let q := modulus R
    let T := productTable R one
    let D := width R
    let N := monus (pred n) j
    let C := borderedCramerReplacement A n j
    Γ ⊢[PRAAx] entry (residueDeterminant q T D U (minorTable A n j) n) zero ≐
      entry (residueDeterminant q T D U (moveResidueColumn C n j N) n) zero := by
  intro q T D N C
  have hl : Γ ⊢[PRAAx] lt zero D :=
    lt_congr (.eqRefl _) hD.eqSymm (Order.lt_succ_of_le (le_refl zero))
  refine residue_determinant_matrix_congr_at q T D U _ _ n zero hq hl
    (equal_residue_matrices_intro q D n _ _ ?_)
  let Δ := matrixEntryContext D n Γ
  let q' := shiftThree q
  let A' := shiftThree A
  let n' := shiftThree n
  let j' := shiftThree j
  let N' := monus (pred n') j'
  let i : PTm (k+3) := var 2
  let c : PTm (k+3) := var 1
  have row : Δ ⊢[PRAAx] lt i n' := matrix_entry_row_bound D n
  have col : Δ ⊢[PRAAx] lt c n' := matrix_entry_column_bound D n
  have chosen : Δ ⊢[PRAAx] lt j' n' := by
    simpa only [Δ, n', j', shiftThree, Fm.shift, Syn.shift, subst_lt] using matrix_entry_hyp D n hj
  have last : Δ ⊢[PRAAx] n' ≐ succ (pred n') :=
    positive_form n' (le_trans (Order.succ_le_succ (zero_le j')) chosen)
  have advance := (eq_add_of_le (Order.le_of_lt_succ (lt_congr (.eqRefl j') last chosen))).eqSymm
  have move := (move_residue_column_at (borderedCramerReplacement A' n' j') n' j' N' i c row col).eqTrans
    (entry_congr (entry_congr (.eqRefl _) (.eqRefl i))
      (by ipra_congr (movedColumnAddress (var 0) (var 1) (var 2) : PTm 3)
        with [.eqRefl j', advance, .eqRefl c]))
  have same := move.eqTrans (shifted_replacement_cell A' n' j' i c row col chosen)
  simpa only [Δ, N, C, A', n', j', N', q', i, c, shiftThree, Syn.shift, rem, PTm.subst_pred,
    subst_minorTable, subst_moveResidueColumn, subst_borderedCramerReplacement, PTm.subst_monus] using
      (congrAp2 remF (entry_congr same.eqSymm (.eqRefl (var 0))) (.eqRefl q'))

/-- The signed deleted minor equals the negative of the literal Cramer
replacement determinant. The sign includes the exact column move. -/
theorem ordered_minor_cramer_sign (R U A n j : PTm k)
    (hq : Γ ⊢[PRAAx] le two (modulus R)) (hD : Γ ⊢[PRAAx] width R ≐ one)
    (hj : Γ ⊢[PRAAx] lt j n) :
    let q := modulus R
    let T := productTable R one
    let D := width R
    let minor := entry (residueDeterminant q T D U (minorTable A n j) n) zero
    let cramer := entry (residueDeterminant q T D U (borderedCramerReplacement A n j) n) zero
    Γ ⊢[PRAAx] rem (residueSignBit q (par (n+j)) * minor) q ≐ rem (monus q one * cramer) q := by
  intro q T D minor cramer
  let last := pred n
  let N := monus last j
  have nSucc : Γ ⊢[PRAAx] n ≐ succ last := positive_form n (le_trans (Order.succ_le_succ (zero_le j)) hj)
  have advance : Γ ⊢[PRAAx] j+N ≐ last :=
    (eq_add_of_le (Order.le_of_lt_succ (lt_congr (.eqRefl j) nSucc hj))).eqSymm
  have live : Γ ⊢[PRAAx] lt (j+N) n := lt_congr advance.eqSymm nSucc.eqSymm (le_refl (succ last))
  have q1 := le_trans le_one_two hq
  have moved := (ordered_minor_movement R U A n j q1 hD hj).eqTrans
    (scalar_residue_column_movement_sign R U (borderedCramerReplacement A n j) n j N hq hD live)
  have clock : Γ ⊢[PRAAx] n+j+N ≐ two*last+one :=
    (add_assoc n j N).eqTrans ((congrAdd nSucc advance).eqTrans (by ipra_ring))
  have odd : Γ ⊢[PRAAx] par (par (n+j) + par N) ≐ one :=
    (par_add (n+j) N).eqSymm.eqTrans ((congrAp1 parF clock).eqTrans (par_double_succ last))
  have weight : Γ ⊢[PRAAx] residueSignBit q (par (par (n+j) + par N)) ≐ monus q one := sel_one odd
  exact (congrAp2 remF (congrMul (.eqRefl (residueSignBit q (par (n+j)))) moved) (.eqRefl q)).eqTrans
    ((residue_sign_nested q (par (n+j)) (par N) cramer q1 (par_cases (n+j)) (par_cases N)).eqTrans
      (congrAp2 remF (congrMul weight (.eqRefl cramer)) (.eqRefl q)))

/-- The actual cofactor summand is the negative Cramer determinant
weighted by the entry in the same column of the border row. -/
theorem bordered_cofactor_cramer (R U A n j : PTm k)
    (hq : Γ ⊢[PRAAx] le two (modulus R)) (hD : Γ ⊢[PRAAx] width R ≐ one)
    (hj : Γ ⊢[PRAAx] lt j n) :
    let q := modulus R
    let T := productTable R one
    let D := width R
    let a := entry (cell A n j) zero
    let cramer := entry (residueDeterminant q T D U (borderedCramerReplacement A n j) n) zero
    Γ ⊢[PRAAx] rem (residueLastRowCofactor q T D U A n zero j) q ≐
      rem (monus q one * (a * cramer)) q := by
  intro q T D a cramer
  let B := residueDeterminant q T D U (minorTable A n j) n
  let minor := entry B zero
  let sign := residueSignBit q (par (n+j))
  have pos := Common.pos_of_one_le (le_trans le_one_two hq)
  have read := scalar_residue_product_coordinate R (cell A n j) B hq hD
  have ordered := ordered_minor_cramer_sign R U A n j hq hD hj
  have removeRem : Γ ⊢[PRAAx] rem (sign * rem (a*minor) q) q ≐ rem (sign * (a*minor)) q :=
    rem_mul_congr pos (.eqRefl _) (rem_rem' (a*minor) pos)
  change Γ ⊢[PRAAx] rem (sign * entry (productVector q T D (cell A n j) B) zero) q ≐ _
  exact (congrAp2 remF (congrMul (.eqRefl sign) read) (.eqRefl q)).eqTrans (removeRem.eqTrans
    ((congrAp2 remF (by ipra_ring : Γ ⊢[PRAAx] sign * (a*minor) ≐ (sign*minor)*a) (.eqRefl q)).eqTrans
      ((rem_mul_congr pos ordered (.eqRefl (rem a q))).eqTrans
        (congrAp2 remF (by ipra_ring) (.eqRefl q)))))

private def weightedCramerTerm (R U A n j : PTm k) : PTm k :=
  entry (cell A n j) zero * entry (residueDeterminant (modulus R) (productTable R one) (width R)
    U (borderedCramerReplacement A n j) n) zero

ipra_subst weightedCramerTerm [subst_entry, subst_cell, PTm.subst_mul, subst_residueDeterminant,
  modulus, width, subst_productTable, subst_fstT, subst_sndT, subst_borderedCramerReplacement,
  ConciseIPRA.PTm.subst_zero, ConciseIPRA.PTm.subst_succ]

private def weightedCramerData (R U A n : PTm k) : PTm k := pairVector 3 ![R,U,A,n]
ipra_subst weightedCramerData [pairVector, subst_pairT]

private def weightedCramerBody : PTm 2 :=
  let x := var 1
  weightedCramerTerm (pairVectorField 3 x 0) (pairVectorField 3 x 1)
    (pairVectorField 3 x 2) (pairVectorField 3 x 3) (var 0)

private theorem weighted_cramer_body_at (R U A n j : PTm k) :
    Γ ⊢[PRAAx] inst2 weightedCramerBody j (weightedCramerData R U A n) ≐ weightedCramerTerm R U A n j := by
  simp only [weightedCramerBody, inst2, subst_weightedCramerTerm, subst_pairVectorField, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  let data := ![R,U,A,n]
  let read (i : Fin 4) : Γ ⊢[PRAAx] pairVectorField 3 (weightedCramerData R U A n) i ≐ data i :=
    pairVectorField_eq 3 data (.eqRefl _) i
  have f0 : data 0 = R := rfl
  have f1 : data 1 = U := rfl
  have f2 : data 2 = A := rfl
  have f3 : data 3 = n := rfl
  ipra_congr (weightedCramerTerm (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
    with [read 0, read 1, read 2, read 3, .eqRefl j] using [f0, f1, f2, f3]

/-- The exact Cramer expansion for the source row of the border.
The appended row's original generator entries weight the determinants. -/
def borderCramerWeightedSum (R U A n : PTm k) : PTm k :=
  ap2 (sumF weightedCramerBody) n (weightedCramerData R U A n)

private theorem signed_cofactor_prefix (R U A n : PTm k)
    (hq : Γ ⊢[PRAAx] le two (modulus R)) (hD : Γ ⊢[PRAAx] width R ≐ one) :
    let q := modulus R
    let T := productTable R one
    let D := width R
    Γ ⊢[PRAAx] rem (residueLastRowCofactorPrefix q T D U A n zero n) q ≐
      rem (monus q one * borderCramerWeightedSum R U A n) q := by
  intro q T D
  refine residue_cofactor_prefix_scale weightedCramerBody q T D U A n zero n (monus q one)
    (weightedCramerData R U A n) (le_trans le_one_two hq) (.allI (.impI ?_))
  let n' := Syn.shift n
  let R' := Syn.shift R
  let U' := Syn.shift U
  let A' := Syn.shift A
  let q' := modulus R'
  let j : PTm (k+1) := var 0
  let Δ := lt j n' :: Γ.map Fm.shift
  have j' : Δ ⊢[PRAAx] lt j n' := Prf.hyp0
  have shiftQ : Γ.map Fm.shift ⊢[PRAAx] le two (Syn.shift (modulus R)) := shift_two_le hq
  have q2 : Δ ⊢[PRAAx] le two q' := by
    simpa only [Δ, q', R', Syn.shift, modulus, subst_fstT] using shiftQ.wk
  have d1 : Δ ⊢[PRAAx] width R' ≐ one := by
    simpa only [Δ, R', Fm.shift, Fm.subst_eq, width, Syn.shift, subst_fstT, subst_sndT,
      ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero] using hD.shift.wk
  have body := weighted_cramer_body_at (Γ := Δ) R' U' A' n' j
  have read := (bordered_cofactor_cramer R' U' A' n' j q2 d1 j').eqTrans
    (congrAp2 remF (congrMul (.eqRefl (monus q' one)) body.eqSymm) (.eqRefl q'))
  simpa only [Δ, j, q', q, T, D, A', n', U', R', modulus, width, subst_fstT, subst_sndT,
    Syn.shift, subst_weightedCramerData, subst_productTable, PTm.subst_monus,
    ConciseIPRA.PTm.subst_zero, ConciseIPRA.PTm.subst_succ, one] using read

/-- At the actual rank-selected trace minor, its determinant times
each source generator entry is the corresponding weighted Cramer sum. -/
theorem computed_average_trace_generator_cramer_all_rows (p K d a r t c i j : PTm k)
    (hp : Γ ⊢[PRAAx] prime p)
    (hi : Γ ⊢[PRAAx] lt i (pw K d))
    (hj : Γ ⊢[PRAAx] lt j (pw K d * exponentCount (momentProfile K d))) :
    let R := orbitTraceScalarPacket p K d c
    let q := modulus R
    let U := unitVector R
    let n := orbitRank R one K d a r t (pw K d)
    let w := orbitMinorSearch R one K d a r t n
    let w' := orbitBorderWord K d n w i j
    let G := packOrbitGenerators R (orbitGeneratorMatrix K d a r t) (pw K d)
      (pw K d * exponentCount (momentProfile K d))
    let A := orbitMinorTable G K d (succ n) w'
    let det := orbitMinorCandidateDet R one K d a r t n w
    Γ ⊢[PRAAx] rem (entry (cell G i j) zero * det) q ≐ rem (borderCramerWeightedSum R U A n) q := by
  intro R q U n w w' G A det
  let z := residueLastRowCofactorPrefix q (productTable R one) (width R) U A n zero n
  let y := borderCramerWeightedSum R U A n
  let x := entry (cell G i j) zero * det
  let sign := monus q one
  have q2 : Γ ⊢[PRAAx] le two q := orbit_trace_scalar_modulus_nontrivial p K d c hp
  have q1 := le_trans le_one_two q2
  have pos := Common.pos_of_one_le q1
  have fields := orbit_trace_scalar_packet_fields (Γ := Γ) p K d c
  have cofactors : Γ ⊢[PRAAx] rem z q ≐ rem (sign*y) q :=
    signed_cofactor_prefix R U A n q2 fields.andE₂.andE₁
  have cancelX : Γ ⊢[PRAAx] rem (x+z) q ≐ zero :=
    (congrAp2 remF (add_comm x z) (.eqRefl q)).eqTrans
      (computed_average_trace_bordered_column_relation_all_rows p K d a r t c i j hp hi hj)
  have times : Γ ⊢[PRAAx] y+sign*y ≐ q*y :=
    (congrAdd (one_mul y).eqSymm (.eqRefl _)).eqTrans ((add_mul _ _ _).eqSymm.eqTrans
      (congrMul (eq_add_of_le q1).eqSymm (.eqRefl y)))
  have cancelY : Γ ⊢[PRAAx] rem (y+z) q ≐ zero :=
    (rem_add_congr pos (.eqRefl (rem y q)) cofactors).eqTrans
      ((congrAp2 remF (times.eqTrans (zero_add _).eqSymm) (.eqRefl q)).eqTrans
        ((rem_add_mul' pos).eqTrans (rem_zero q)))
  exact rem_of_balanced_add pos (.eqRefl (x+z)) (.eqRefl (y+z)) (.eqRefl (rem z q))
    (cancelX.eqTrans cancelY.eqSymm)

/-- At the actual rank-selected trace minor, its determinant times
each source generator entry is the corresponding weighted Cramer sum. -/
theorem computed_average_trace_generator_cramer (p K d a r t c i j : PTm k)
    (hp : Γ ⊢[PRAAx] prime p)
    (hi : Γ ⊢[PRAAx] lt i (pw K d))
    (hj : Γ ⊢[PRAAx] lt j (pw K d * exponentCount (momentProfile K d))) :
    let R := orbitTraceScalarPacket p K d c
    let q := modulus R
    let U := unitVector R
    let n := orbitRank R one K d a r t (pw K d)
    let w := orbitMinorSearch R one K d a r t n
    let w' := orbitBorderWord K d n w i j
    let G := packOrbitGenerators R (orbitGeneratorMatrix K d a r t) (pw K d)
      (pw K d * exponentCount (momentProfile K d))
    let A := orbitMinorTable G K d (succ n) w'
    let det := orbitMinorCandidateDet R one K d a r t n w
    (Γ ⊢[PRAAx] lt n (pw K d)) →
    (Γ ⊢[PRAAx] rem (entry (cell G i j) zero * det) q ≐ rem (borderCramerWeightedSum R U A n) q) := by
  intro R q U n w w' G A det _
  exact computed_average_trace_generator_cramer_all_rows p K d a r t c i j hp hi hj


end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthAverageOrbitCofactor
