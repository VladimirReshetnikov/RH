import IPRADerivations.Analysis.Polynomials.CompanionMatrices.GaussianCharacteristicInteger
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianResidueDot
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedHornerAlgebra
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.FrameLiftedObstruction
import IPRADerivations.Foundations.BoundedSyntaxInduction

/-! # Variable-size Cayley–Hamilton for packed residue matrices

For any modulus `Q ≥ 2` (prime or composite) and any numerical matrix size
`m : PTm n`, embed the `m × m` packed matrix `M` over `ℤ/Qℤ` into an `m × m`
Gaussian-rational integer-cell table `embeddedPacked Q m M`. Its characteristic
polynomial `det(zI - A)` has integer coefficients whose natural residues modulo
`Q` form a monic coefficient program `packedCharpolyCoeff` that annihilates `M`
via Horner evaluation: `horner packedCharpolyCoeff Q m M (packedCharpolyData Q m M) (succ m) ≐ zero`. -/

set_option autoImplicit false
set_option maxHeartbeats 300000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm formula)
open LeanProofs.IPRA.Foundations.FiniteSetExponential (rem_of_lt)
open GaussianCharacteristicVariation (intTable subst_intTable intTable_at
  rightHorner subst_rightHorner rightHorner_zero rightHorner_succ rightHornerStep_lookup
  zeroTable_lookup isIntCell_polynomial cayley_hamilton_cell)
open GaussianIntegerCell (isIntCell isIntCell_signed integral_of_isIntCell)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalCharacteristicPolynomial (polynomial subst_polynomial polynomial_monic)
open GaussianRationalFiberVandermonde (table subst_table table_lookup delta)
open GaussianRationalHorner (qzero)
open GaussianRationalLagrangeCardinals (delta_equal delta_unequal)
open GaussianRationalMatrixFiniteSums (matrixProduct subst_matrixProduct product_lookup)
open GaussianResidueDot (holds_rem_eq holds_scalar_dot)
open GaussianSignedScalar (signed signed_zero signed_one)
open SpreadNeighborIntegralResidue (holds subst_holds)
open SpreadNeighborScalar (residue subst_residue nat_residue)

variable {n : ℕ} {Γ : List (Fm PTm n)} {Q p m d i x k j r s l M B C R D : PTm n} {U : PTm 2}

private def embedPackedBody : PTm 3 :=
  let a := var 2
  signed (entry (fstT a) (fstT (sndT a)) (sndT (sndT a)) (var 0) (var 1)) zero

def embeddedPacked (Q m M : PTm n) : PTm n :=
  table embedPackedBody m m (pairT Q (pairT m M))

def packedCharpolyData (Q m M : PTm n) : PTm n :=
  pairT (polynomial (embeddedPacked Q m M) m) Q

def packedCharpolyCoeff : PTm 2 :=
  residue (Foundations.MasterCertificate.entry (fstT (var 1)) (var 0)) (sndT (var 1))

ipra_subst embeddedPacked [subst_table, subst_pairT]
ipra_subst packedCharpolyData [subst_pairT, subst_polynomial, subst_embeddedPacked]

private theorem residue_congr {q q' Q : PTm n} (h : Γ ⊢[PRAAx] q ≐ q') :
    Γ ⊢[PRAAx] residue q Q ≐ residue q' Q := by
  ipra_rw [h] using [subst_residue]

theorem embeddedPacked_lookup (Q m M i j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] cell (embeddedPacked Q m M) i j ≐ signed (entry Q m M i j) zero := by
  have e := table_lookup embedPackedBody m m (pairT Q (pairT m M)) i j hi hj
  simp only [embedPackedBody, GaussianSignedScalar.subst_signed, subst_entry,
    subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] at e
  have hz : Syn.subst ![i, j, pairT Q (pairT m M)] (zero : PTm 3) = (zero : PTm n) := by
    simp only [zero, Syn.subst, PTm.sub]
    congr 1; funext k; exact k.elim0
  rw [hz] at e
  refine e.eqTrans (GaussianSignedScalar.signed_congr_parts ?_ (.eqRefl zero))
  have h1 : Γ ⊢[PRAAx] fstT (pairT Q (pairT m M)) ≐ Q := fst_pair _ _
  have h2 : Γ ⊢[PRAAx] fstT (sndT (pairT Q (pairT m M))) ≐ m := (snd_pair _ _).fstE
  have h3 : Γ ⊢[PRAAx] sndT (sndT (pairT Q (pairT m M))) ≐ M := (snd_pair _ _).sndE
  ipra_rw [h1, h2, h3] using [subst_entry]

theorem packedCharpolyCoeff_at (Q m M k : PTm n) :
    Γ ⊢[PRAAx] inst2 packedCharpolyCoeff k (packedCharpolyData Q m M) ≐
      residue (Foundations.MasterCertificate.entry (polynomial (embeddedPacked Q m M) m) k) Q := by
  ipra_eval [packedCharpolyCoeff, packedCharpolyData, subst_residue, Foundations.MasterCertificate.subst_entry]

theorem packedCharpolyCoeff_monic (Q m M : PTm n) :
    Γ ⊢[PRAAx] inst2 packedCharpolyCoeff zero (packedCharpolyData Q m M) ≐ one :=
  (packedCharpolyCoeff_at Q m M zero).eqTrans
    ((residue_congr ((polynomial_monic _ _).eqTrans signed_one.eqSymm)).eqTrans (nat_residue one Q))

theorem embeddedPacked_intTable (Q m M : PTm n) :
    Γ ⊢[PRAAx] intTable (embeddedPacked Q m M) m := by
  ipra_enter [hi, hj] using [intTable, GaussianCharacteristicVariation.intRow,
    subst_embeddedPacked, GaussianIntegerCell.subst_isIntCell, subst_cell]
  exact GaussianIntegerCell.isIntCell_congr (embeddedPacked_lookup _ _ _ _ _ hi hj).eqSymm
    (isIntCell_signed _ _)

theorem holds_of_isIntCell {q : PTm n} (hq : Γ ⊢[PRAAx] isIntCell q) (Q : PTm n) :
    Γ ⊢[PRAAx] holds q Q (residue q Q) :=
  .andI (integral_of_isIntCell hq) (.eqRefl _)

theorem holds_qzero (Q : PTm n) : Γ ⊢[PRAAx] holds qzero Q zero :=
  .andI (integral_of_isIntCell GaussianIntegerCell.isIntCell_qzero)
    (congrAp2 remF ((residue_congr signed_zero.eqSymm).eqTrans (nat_residue zero Q)) (.eqRefl _))

private theorem holds_congr {q q' Q r r' : PTm n}
    (hq : Γ ⊢[PRAAx] q ≐ q') (hr : Γ ⊢[PRAAx] r ≐ r')
    (h : Γ ⊢[PRAAx] holds q Q r) : Γ ⊢[PRAAx] holds q' Q r' := by
  ipra_rw [hq.eqSymm, hr.eqSymm] using [subst_holds]
  exact h

theorem holds_embeddedPacked (Q m M i j : PTm n)
    (hQ : Γ ⊢[PRAAx] le one Q) (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] holds (cell (embeddedPacked Q m M) i j) Q (entry Q m M i j) := by
  have e := embeddedPacked_lookup Q m M i j hi hj
  have h := SpreadNeighborIntegralResidue.read hQ
    ((GaussianTranslatedNonconstant.recode_eq _ (GaussianIntegerCell.canonical_of_isIntCell
      (GaussianIntegerCell.isIntCell_congr e.eqSymm (isIntCell_signed _ _)))).eqTrans e)
  exact .andI h.andE₁ (h.andE₂.eqTrans (congrAp2 remF (by ipra_ring) (.eqRefl _)))

private theorem holds_delta (Q i j : PTm n) (hQ : Γ ⊢[PRAAx] le one Q) :
    Γ ⊢[PRAAx] holds (delta i j) Q (eqb j i) := by
  ipra_cases (eq_or_ne i j) as [eq, ne] with [hQ]
  · ipra_rw [eqb_of_eq eq.eqSymm] using [subst_holds]
    have h1 := SpreadNeighborIntegralResidue.read hQ
      ((GaussianTranslatedNonconstant.recode_congr (delta_equal i j eq)).eqTrans
        ((GaussianTranslatedNonconstant.recode_eq _ GaussianRationalSyntheticDivision.qone_canonical).eqTrans
          signed_one.eqSymm))
    exact .andI h1.andE₁ (h1.andE₂.eqTrans (congrAp2 remF (by ipra_ring) (.eqRefl _)))
  · have ne' : neg (i ≐ j) :: Γ ⊢[PRAAx] neg (j ≐ i) :=
      Prf.impI (Prf.impE Prf.hyp1 Prf.hyp0.eqSymm)
    ipra_rw [eqb_of_ne ne'] using [subst_holds]
    have h0 := SpreadNeighborIntegralResidue.read hQ
      ((GaussianTranslatedNonconstant.recode_congr (delta_unequal i j ne)).eqTrans
        ((GaussianTranslatedNonconstant.recode_eq _ GaussianRationalSyntheticDivision.qzero_canonical).eqTrans
          signed_zero.eqSymm))
    exact .andI h0.andE₁ (h0.andE₂.eqTrans (congrAp2 remF (by ipra_ring) (.eqRefl _)))

private def colEntryBody : PTm 2 :=
  entry (fstT (var 1)) (fstT (sndT (var 1))) (fstT (sndT (sndT (var 1)))) (var 0) (sndT (sndT (sndT (var 1))))
private def rowEntryBody : PTm 2 :=
  entry (fstT (var 1)) (fstT (sndT (var 1))) (fstT (sndT (sndT (var 1)))) (sndT (sndT (sndT (var 1)))) (var 0)

private theorem colEntryBody_at (Q m M l b : PTm n) :
    Γ ⊢[PRAAx] inst2 colEntryBody b (pairT Q (pairT m (pairT M l))) ≐ entry Q m M b l := by
  ipra_eval [colEntryBody, subst_entry]

private theorem rowEntryBody_at (Q m K s b : PTm n) :
    Γ ⊢[PRAAx] inst2 rowEntryBody b (pairT Q (pairT m (pairT K s))) ≐ entry Q m K s b := by
  ipra_eval [rowEntryBody, subst_entry]

def holdsRow (A Q m K s : PTm n) : Fm PTm n :=
  Fm.all (lt (var 0) (Syn.shift m) ⟶
    holds (cell (Syn.shift A) (Syn.shift s) (var 0)) (Syn.shift Q)
      (entry (Syn.shift Q) (Syn.shift m) (Syn.shift K) (Syn.shift s) (var 0)))

def holdsTable (A Q m K : PTm n) : Fm PTm n :=
  Fm.all (lt (var 0) (Syn.shift m) ⟶
    holdsRow (Syn.shift A) (Syn.shift Q) (Syn.shift m) (Syn.shift K) (var 0))

ipra_subst holdsRow [Syn.subst_shift, Syn.shift_subst, subst_holds, subst_cell, subst_entry]
ipra_subst holdsTable [Syn.subst_shift, Syn.shift_subst, subst_holdsRow]

theorem holdsTable_at {A Q m K s l : PTm n}
    (h : Γ ⊢[PRAAx] holdsTable A Q m K)
    (hs : Γ ⊢[PRAAx] lt s m) (hl : Γ ⊢[PRAAx] lt l m) :
    Γ ⊢[PRAAx] holds (cell A s l) Q (entry Q m K s l) := by
  ipra_elim h at s with [hs] using [holdsTable] at l with [hl] using [holdsRow]

private def holdsB {d : ℕ} (q D r : PTm d) : BFm d :=
  .and
    (.eq (GaussianTranslatedNonconstant.recode q)
      (SourceCoefficientReductionSignedScalar.signed
        (SourceCoefficientReductionIntegerReading.integerPos q)
        (SourceCoefficientReductionIntegerReading.integerNeg q)))
    (.eq (rem (residue q D) D) (rem r D))

private def rhGenProg (F : PTm 2) (A P Q m M D r t : PTm n) : Fm PTm n :=
  le t r ⟶ holdsTable (rightHorner P A m t) Q m (horner F Q m M D t)

private def rhGenCheck (F : PTm 2) (A P Q m M D r t : PTm n) : BFm n :=
  .imp (.le t r) (.all m (.all (Syn.shift m)
    (holdsB
      (cell (Syn.shift (Syn.shift (rightHorner P A m t))) (var 1) (var 0))
      (Syn.shift (Syn.shift Q))
      (entry (Syn.shift (Syn.shift Q)) (Syn.shift (Syn.shift m))
        (Syn.shift (Syn.shift (horner F Q m M D t))) (var 1) (var 0)))))

private theorem formula_rhGenCheck (F : PTm 2) (A P Q m M D r t : PTm n) :
    formula (rhGenCheck F A P Q m M D r t) = rhGenProg F A P Q m M D r t := rfl

ipra_subst rhGenProg [subst_holdsTable, subst_rightHorner, subst_horner]

private theorem holds_rightHornerStep_of_coeffs (F : PTm 2) (A P Q m M D t s l : PTm n)
    (hQ : Γ ⊢[PRAAx] le two Q) (hM : Γ ⊢[PRAAx] lt M (size Q m m))
    (hA : Γ ⊢[PRAAx] holdsTable A Q m M)
    (ih : Γ ⊢[PRAAx] holdsTable (rightHorner P A m t) Q m (horner F Q m M D t))
    (hPt : Γ ⊢[PRAAx] holds (Foundations.MasterCertificate.entry P t) Q (inst2 F t D))
    (hs : Γ ⊢[PRAAx] lt s m) (hl : Γ ⊢[PRAAx] lt l m) :
    Γ ⊢[PRAAx] holds (cell (rightHorner P A m (succ t)) s l) Q
      (entry Q m (horner F Q m M D (succ t)) s l) := by
  have h1 := le_trans Common.one_le_two hQ
  have hmul : Γ ⊢[PRAAx] holds
      (cell (matrixProduct (rightHorner P A m t) A m) s l) Q
      (dot Q m m (horner F Q m M D t) M s l) := by
    refine holds_congr (product_lookup _ _ m s l hs hl).eqSymm (.eqRefl _) ?_
    refine holds_scalar_dot rowEntryBody colEntryBody factor
      (rightHorner P A m t) A m s l Q
      (pairT Q (pairT m (pairT (horner F Q m M D t) s)))
      (pairT Q (pairT m (pairT M l)))
      (pairT (pairT s l) (args Q m m (horner F Q m M D t) M))
      h1 ?_ ?_ ?_
    · ipra_enter [hb] with [ih, hs] using [subst_holdsTable, subst_holds, subst_cell, subst_entry,
        subst_inst2, subst_pairT]
      exact holds_congr (.eqRefl _) (rowEntryBody_at _ _ _ _ _).eqSymm
        (holdsTable_at ih hs hb)
    · ipra_enter [hb] with [hA, hl] using [subst_holdsTable, subst_holds, subst_cell, subst_entry,
        subst_inst2, subst_pairT]
      exact holds_congr (.eqRefl _) (colEntryBody_at _ _ _ _ _).eqSymm
        (holdsTable_at hA hb hl)
    · ipra_enter [_hb] using [subst_inst2, subst_pairT, subst_args]
      let Γ' : List (Fm PTm (n + 1)) := lt (var 0) (Syn.shift m) :: List.map Fm.shift Γ
      let H' := horner F (Syn.shift Q) (Syn.shift m) (Syn.shift M) (Syn.shift D) (Syn.shift t)
      have f1 := rowEntryBody_at (Γ := Γ') (Syn.shift Q) (Syn.shift m) H' (Syn.shift s) (var 0)
      have f2 := colEntryBody_at (Γ := Γ') (Syn.shift Q) (Syn.shift m) (Syn.shift M) (Syn.shift l) (var 0)
      have ff := factor_at (Γ := Γ') (Syn.shift Q) (Syn.shift m) (Syn.shift m)
        H' (Syn.shift M) (Syn.shift s) (Syn.shift l) (var 0)
      exact ff.eqTrans ((mul_comm _ _).eqTrans (congrMul f2.eqSymm f1.eqSymm))
  have hterm := SpreadNeighborIntegralResidue.add h1 hmul
    (SpreadNeighborIntegralResidue.multiply h1 (holds_delta Q s l h1) hPt)
  have hcomm := horner_commute F D t hQ hM
  have hLHS := rightHornerStep_lookup P A (rightHorner P A m t) m t s l hs hl
  have hRHS : Γ ⊢[PRAAx]
      rem (entry Q m (horner F Q m M D (succ t)) s l) Q ≐
      rem (dot Q m m (horner F Q m M D t) M s l + eqb l s * inst2 F t D) Q := by
    ipra_rw [horner_succ] using [subst_entry]
    unfold hornerStep
    have e1 := add_at (mul Q m m m M (horner F Q m M D t)) (scalarMatrix Q m (inst2 F t D)) h1 hs hl
    have e2 : Γ ⊢[PRAAx] entry Q m (mul Q m m m M (horner F Q m M D t)) s l ≐
        rem (dot Q m m (horner F Q m M D t) M s l) Q := by
      ipra_rw [hcomm] using [subst_entry]
      exact mul_at m (horner F Q m M D t) M h1 hs hl
    have e4 := scalarMatrix_entry m (inst2 F t D) s l hQ hs hl
    have pos := Common.pos_of_two_le hQ
    exact (GRH.rem_eq_of_eq_rem pos e1).eqTrans
      (GRH.rem_add_congr pos (GRH.rem_eq_of_eq_rem pos e2)
        (GRH.rem_eq_of_eq_rem pos e4))
  ipra_rw [rightHorner_succ] using [subst_holds, subst_cell]
  have ht := holds_congr hLHS.eqSymm (.eqRefl _) hterm
  exact .andI ht.andE₁ (ht.andE₂.eqTrans hRHS.eqSymm)

theorem holds_rightHorner_of_coeffs (F : PTm 2) (A P Q m M D r : PTm n)
    (hQ : Γ ⊢[PRAAx] le two Q) (hM : Γ ⊢[PRAAx] lt M (size Q m m))
    (hA : Γ ⊢[PRAAx] holdsTable A Q m M)
    (hP : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift r) ⟶
      holds (Foundations.MasterCertificate.entry (Syn.shift P) (var 0)) (Syn.shift Q)
        (inst2 F (var 0) (Syn.shift D)))) :
    Γ ⊢[PRAAx] holdsTable (rightHorner P A m r) Q m (horner F Q m M D r) := by
  let S := rhGenCheck F (Syn.shift A) (Syn.shift P) (Syn.shift Q) (Syn.shift m)
    (Syn.shift M) (Syn.shift D) (Syn.shift r) (var 0)
  have all : Γ ⊢[PRAAx] Fm.all (rhGenProg F (Syn.shift A) (Syn.shift P) (Syn.shift Q)
      (Syn.shift m) (Syn.shift M) (Syn.shift D) (Syn.shift r) (var 0)) := by
    change Γ ⊢[PRAAx] Fm.all (formula S)
    apply Foundations.BoundedSyntaxInduction.induction S
    · simp only [S, formula_rhGenCheck, subst_rhGenProg, Syn.subst_var, Syn.inst_zero,
        Syn.subst_inst_shift]
      unfold rhGenProg holdsTable holdsRow
      ipra_enter [_h0, hs, hl] with [hQ] using
        [subst_holds, subst_cell, subst_rightHorner, subst_entry, subst_horner]
      ipra_scope [s, l] sh Δ shifting [Q, m, M]
      have h1' := le_trans Common.one_le_two hQ
      ipra_rw [rightHorner_zero, horner_zero] using [subst_holds, subst_cell, subst_entry]
      have hlhs := zeroTable_lookup m' s l hs hl
      have hrhs := GRH.coef_zero_word h1' (l * m' + s)
      exact holds_congr hlhs.eqSymm hrhs.eqSymm (holds_qzero Q')
    · simp only [S, formula_rhGenCheck, subst_rhGenProg, Syn.subst_var, Syn.repl_zero,
        subst_repl_shift]
      ipra_step [ih] with [hQ, hM, hA, hP] using [subst_rhGenProg, subst_size, subst_holdsTable]
      unfold rhGenProg
      ipra_enter [hsucc] with [ih, hQ, hM, hA, hP] using [subst_rhGenProg, subst_size, subst_holdsTable]
      ipra_scope t sh Δ shifting [A, P, Q, m, M, D, r]
      have ih' := ih.impE (le_trans (le_succ_self t) hsucc)
      have hlt : Δ ⊢[PRAAx] lt t r' := hsucc
      have hPt : Δ ⊢[PRAAx] holds (Foundations.MasterCertificate.entry P' t) Q' (inst2 F t D') := by
        have hcomp (v : PTm n) :
            Syn.subst (Syn.inst t)
              (Syn.subst (Syn.up (fun i => var i.succ)) (Syn.subst (fun i => var i.succ) v)) =
            Syn.subst (fun i => var i.succ) v := by
          simp only [Syn.subst_subst]
          congr 1
        have hp' := Prf.allE t hP
        simp only [Fm.subst_imp, subst_lt, subst_holds, Foundations.MasterCertificate.subst_entry,
          subst_inst2, Syn.subst_var, Syn.inst_zero, hcomp] at hp'
        exact hp'.impE hlt
      unfold holdsTable holdsRow
      ipra_enter [hs, hl] with [ih', hQ, hM, hA, hPt] using
        [subst_holdsTable, subst_rightHorner, subst_horner, subst_size, subst_holds,
         Foundations.MasterCertificate.subst_entry, subst_inst2]
      ipra_scope [s, l] sh2 Δ2
      exact holds_rightHornerStep_of_coeffs F (sh2 A') (sh2 P') (sh2 Q') (sh2 m') (sh2 M')
        (sh2 D') (sh2 t) s l hQ hM hA ih' hPt hs hl
  have out : Γ ⊢[PRAAx] rhGenProg F A P Q m M D r r := by
    ipra_elim all at r using [subst_rhGenProg]
  exact out.impE (le_refl r)

theorem holds_rightHorner_packed (Q m M r : PTm n)
    (hQ : Γ ⊢[PRAAx] le two Q) (hM : Γ ⊢[PRAAx] lt M (size Q m m))
    (hr : Γ ⊢[PRAAx] le r (succ m)) :
    Γ ⊢[PRAAx] holdsTable
      (rightHorner (polynomial (embeddedPacked Q m M) m) (embeddedPacked Q m M) m r) Q m
      (horner packedCharpolyCoeff Q m M (packedCharpolyData Q m M) r) := by
  have h1 := le_trans Common.one_le_two hQ
  refine holds_rightHorner_of_coeffs packedCharpolyCoeff
    (embeddedPacked Q m M) (polynomial (embeddedPacked Q m M) m)
    Q m M (packedCharpolyData Q m M) r hQ hM ?_ ?_
  · unfold holdsTable holdsRow
    ipra_enter [hs, hl] with [h1] using [subst_holds, subst_cell, subst_embeddedPacked, subst_entry]
    exact holds_embeddedPacked _ _ _ _ _ h1 hs hl
  · ipra_enter [ht] with [hr] using [subst_holds, Foundations.MasterCertificate.subst_entry,
      subst_polynomial, subst_embeddedPacked, subst_inst2, subst_packedCharpolyData]
    ipra_scope t sh Δ shifting [Q, m, M, r]
    have htm : Δ ⊢[PRAAx] le t m' := (succ_monus_succ _ _).eqSymm.eqTrans (le_trans ht hr)
    have hi := isIntCell_polynomial (embeddedPacked_intTable Q' m' M') htm
    exact holds_congr (.eqRefl _) (packedCharpolyCoeff_at Q' m' M' t).eqSymm (holds_of_isIntCell hi Q')

/-- Variable-size Cayley–Hamilton for packed matrices over `ℤ/Qℤ` (`Q ≥ 2`, prime or composite). -/
theorem packed_cayley_hamilton (Q m M : PTm n)
    (hQ : Γ ⊢[PRAAx] le two Q) (hM : Γ ⊢[PRAAx] lt M (size Q m m)) :
    Γ ⊢[PRAAx] horner packedCharpolyCoeff Q m M (packedCharpolyData Q m M) (succ m) ≐ zero := by
  have h1 := le_trans Common.one_le_two hQ
  refine ext h1 (horner_lt packedCharpolyCoeff m M _ (succ m) h1) (zero_lt m m h1) ?_
  unfold agree sameColumn
  ipra_enter [hl, hs] with [hQ, hM] using
    [subst_size, subst_entry, subst_horner, subst_packedCharpolyData]
  ipra_scope [l, s] sh Δ shifting [Q, m, M]
  have h1' := le_trans Common.one_le_two hQ
  have hall := holds_rightHorner_packed Q' m' M' (succ m') hQ hM (le_refl (succ m'))
  have hstep := holdsTable_at hall hs hl
  have hch := cayley_hamilton_cell (embeddedPacked Q' m' M') m' s l hs hl
  have hrem := holds_rem_eq hstep
    (holds_congr hch.eqSymm (.eqRefl _) (holds_qzero Q'))
  have hlt := entry_lt m' (horner packedCharpolyCoeff Q' m' M' (packedCharpolyData Q' m' M') (succ m')) s l h1'
  exact (rem_of_lt (Common.pos_of_one_le h1') hlt).eqSymm.eqTrans
    (hrem.eqTrans ((GRH.rem_zero_left h1').eqTrans (GRH.coef_zero_word h1' _).eqSymm))

theorem liftedPath_not_intertwined_power
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] prime m) (hi : Γ ⊢[PRAAx] lt i m)
    (hQ : Γ ⊢[PRAAx] le two Q) (div : Γ ⊢[PRAAx] dvd p Q)
    (steps : Γ ⊢[PRAAx] formSteps U p m i x k)
    (square : let Δ := lineScale Q m i p
      Γ ⊢[PRAAx] mul Q m m m Δ B ≐ mul Q m m m C Δ)
    (inv : Γ ⊢[PRAAx] mul Q m m m B R ≐ unit Q m)
    (hj : Γ ⊢[PRAAx] le two j) (deg : Γ ⊢[PRAAx] m ≐ j * d)
    (D : PTm n) :
    let W := mul Q m m m (liftedPath U Q p m i x k) B
    Γ ⊢[PRAAx] neg (matrixPower Q m
      (horner packedCharpolyCoeff Q m W (packedCharpolyData Q d D) (succ d)) j ≐ zero) :=
  liftedPath_no_power_annihilator hp hm hi hQ div steps square inv hj deg
    (packedCharpolyCoeff_monic Q d D)

#print axioms embeddedPacked_lookup
#print axioms packedCharpolyCoeff_at
#print axioms packedCharpolyCoeff_monic
#print axioms embeddedPacked_intTable
#print axioms holds_embeddedPacked
#print axioms holdsTable_at
#print axioms holds_rightHorner_of_coeffs
#print axioms holds_rightHorner_packed
#print axioms packed_cayley_hamilton
#print axioms liftedPath_not_intertwined_power

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
