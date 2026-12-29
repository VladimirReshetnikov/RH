import IPRADerivations.Analysis.Polynomials.CompanionMatrices.GaussianCharacteristicCayleyHamilton
import IPRADerivations.Analysis.RationalArithmetic.Embeddings.GaussianIntegerCell
import IPRADerivations.Foundations.BoundedSyntaxInduction

/-! # Integrality of characteristic coefficients and right-Horner evaluations

If every entry of an `m × m` Gaussian-rational table `A` is an integer cell
(`isIntCell`), then every coefficient of `det(zI - A)` is an integer cell,
and so is every entry of `rightHorner P A m r` for any integer polynomial `P`. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 19000

namespace LeanProofs.IPRA.Analysis.GaussianCharacteristicVariation

open_ipra
open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm formula)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (count digit digit_bound parity_cases)
open GaussianIntegerCell (isIntCell subst_isIntCell isIntCell_congr isIntCell_qzero
  isIntCell_qone isIntCell_qnegative isIntCell_qadd isIntCell_qmul isIntCell_sum)
open GaussianPolynomialDeterminant (wordCode coefficient_leibniz coefficient_body_at)
open GaussianPolynomialDeterminantTerms (cell subst_cell signPoint stage stage_zero stage_succ)
open GaussianRationalCharacteristicPolynomial (polynomial characteristicTable
  subst_characteristicTable table_lookup_at cell_lookup)
open GaussianRationalFiberVandermonde (delta)
open GaussianRationalMatrixFiniteSums (product_lookup scalar_body_at subst_scalarData)
open GaussianRationalMonicReduction (singleton_lookup)
open GaussianRationalPolynomialProduct (product product_lookup contribution)
open RationalGaussianEmbedding (subst_embed)
open RationalSupMetric (denominatorOf subst_denominatorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A P Q m r j i k N M : PTm n}

def intList (P m : PTm n) : Fm PTm n :=
  Fm.all (lt (var 0) (Syn.shift m) ⟶ isIntCell (entry (Syn.shift P) (var 0)))

def intRow (A m i : PTm n) : Fm PTm n :=
  Fm.all (lt (var 0) (Syn.shift m) ⟶ isIntCell (cell (Syn.shift A) (Syn.shift i) (var 0)))

def intTable (A m : PTm n) : Fm PTm n :=
  Fm.all (lt (var 0) (Syn.shift m) ⟶ intRow (Syn.shift A) (Syn.shift m) (var 0))

ipra_subst intList [Syn.subst_shift, Syn.shift_subst, subst_isIntCell, subst_entry]
ipra_subst intRow [Syn.subst_shift, Syn.shift_subst, subst_isIntCell, subst_cell]
ipra_subst intTable [Syn.subst_shift, Syn.shift_subst, subst_intRow]

theorem intList_at (h : Γ ⊢[PRAAx] intList P m) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] isIntCell (entry P i) := by
  ipra_elim h at i with [hi] using [intList, subst_isIntCell, subst_entry]

private theorem intList_congr_len {L1 L2 : PTm n}
    (h : Γ ⊢[PRAAx] intList P L1) (heq : Γ ⊢[PRAAx] L1 ≐ L2) :
    Γ ⊢[PRAAx] intList P L2 := by
  unfold intList
  ipra_enter [hi] with [h, heq] using [subst_intList, subst_isIntCell, subst_entry]
  exact intList_at h (lt_congr (.eqRefl _) heq.eqSymm hi)

theorem intTable_at (h : Γ ⊢[PRAAx] intTable A m) (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] isIntCell (cell A i j) := by
  ipra_elim h at i with [hi] using [intTable] at j with [hj] using [intRow]

theorem isIntCell_delta (i j : PTm n) : Γ ⊢[PRAAx] isIntCell (delta i j) := by
  ipra_cases (eq_or_ne i j) as [eq, ne]
  · exact isIntCell_congr (GaussianRationalLagrangeCardinals.delta_equal _ _ eq).eqSymm isIntCell_qone
  · exact isIntCell_congr (GaussianRationalLagrangeCardinals.delta_unequal _ _ ne).eqSymm isIntCell_qzero

theorem isIntCell_signPoint (m w : PTm n) : Γ ⊢[PRAAx] isIntCell (signPoint m w) := by
  ipra_cases (parity_cases m w) as [even, odd]
  · exact isIntCell_congr (GaussianPolynomialDeterminantTerms.sign_even m w even).eqSymm isIntCell_qone
  · exact isIntCell_congr (GaussianPolynomialDeterminantTerms.sign_odd m w odd).eqSymm
      (isIntCell_qnegative isIntCell_qone)

theorem isIntCell_product_entry (hP : Γ ⊢[PRAAx] intList P (succ N))
    (hQ : Γ ⊢[PRAAx] intList Q (succ M)) (hk : Γ ⊢[PRAAx] le k (N + M)) :
    Γ ⊢[PRAAx] isIntCell (entry (product P Q N M) k) := by
  refine isIntCell_congr (product_lookup P Q N M k hk).eqSymm (isIntCell_sum _ _ _ ?_)
  ipra_enter [hi] with [hP, hQ, hk] using [subst_intList, subst_entry, subst_isIntCell]
  ipra_scope i sh Δ shifting [P, Q, N, M, k]
  refine isIntCell_congr (GaussianRationalPolynomialProduct.contribution_body_at P' Q' M' k' i).eqSymm ?_
  unfold contribution
  ipra_cases (zero_or_succ (monus (succ k') i)) as [hz, hs] with [hP, hQ, hk, hi]
  · have hsg := (Common.congrSg hz).eqTrans (Signum.sg_zero)
    exact isIntCell_congr (RationalArithmetic.select_zero _ _ _ hsg).eqSymm isIntCell_qzero
  · have hsg := (Common.congrSg hs).eqTrans (Signum.sg_succ (pred (monus (succ k') i)))
    refine isIntCell_congr (RationalArithmetic.select_one _ _ _ hsg).eqSymm ?_
    ipra_cases (lt_or_le (monus k' i) (succ M')) as [hsub, hout] with [hP, hQ, hi]
    · have hpad := GaussianRationalLinearProduct.padded_inside Q' (succ M') (monus k' i) hsub
      exact isIntCell_qmul (intList_at hP hi) (isIntCell_congr hpad.eqSymm (intList_at hQ hsub))
    · have hpad := GaussianRationalLinearProduct.padded_outside Q' (succ M') (monus k' i) hout
      exact isIntCell_qmul (intList_at hP hi) (isIntCell_congr hpad.eqSymm isIntCell_qzero)

private theorem isIntCell_cellPoly (hA : Γ ⊢[PRAAx] intTable A m)
    (hr : Γ ⊢[PRAAx] lt r m) (hj : Γ ⊢[PRAAx] lt j m) (hk : Γ ⊢[PRAAx] lt k (succ one)) :
    Γ ⊢[PRAAx] isIntCell (entry (GaussianRationalCharacteristicPolynomial.cellPolynomial A r j) k) := by
  refine isIntCell_congr (cell_lookup A r j k hk).eqSymm ?_
  unfold GaussianRationalCharacteristicPolynomial.cellCoefficient
  ipra_cases (eq_or_ne k zero) as [hz, hnz] with [hA, hr, hj]
  · exact isIntCell_congr (Foundations.GuardedTotalization.sel_one (eqb_of_eq hz)).eqSymm
      (isIntCell_delta r j)
  · exact isIntCell_congr (Foundations.GuardedTotalization.sel_zero (eqb_of_ne hnz)).eqSymm
      (isIntCell_qnegative (intTable_at hA hr hj))

private def isIntCellB {d : ℕ} (q : PTm d) : BFm d :=
  .and (.eq (denominatorOf (fstT q)) one) (.eq q (RationalGaussianEmbedding.embed (fstT q)))

private def stageProg (A m w r : PTm n) : Fm PTm n :=
  le r m ⟶ intList (stage (characteristicTable A m) m one w r) (succ r)

private def stageCheck (A m w r : PTm n) : BFm n :=
  .imp (.le r m) (.all (succ r)
    (isIntCellB (entry (Syn.shift (stage (characteristicTable A m) m one w r)) (var 0))))

private theorem formula_stageCheck (A m w r : PTm n) :
    formula (stageCheck A m w r) = stageProg A m w r := rfl

ipra_subst stageProg [subst_intList, GaussianPolynomialDeterminantTerms.subst_stage,
  subst_characteristicTable, one]

theorem isIntCell_stage (w r : PTm n) (hA : Γ ⊢[PRAAx] intTable A m) (hr : Γ ⊢[PRAAx] le r m) :
    Γ ⊢[PRAAx] intList (stage (characteristicTable A m) m one w r) (succ r) := by
  let S := stageCheck (Syn.shift A) (Syn.shift m) (Syn.shift w) (var 0)
  have all : Γ ⊢[PRAAx] Fm.all (stageProg (Syn.shift A) (Syn.shift m) (Syn.shift w) (var 0)) := by
    change Γ ⊢[PRAAx] Fm.all (formula S)
    apply Foundations.BoundedSyntaxInduction.induction S
    · simp only [S, formula_stageCheck, subst_stageProg, Syn.subst_var, Syn.inst_zero,
        Syn.subst_inst_shift]
      unfold stageProg intList
      ipra_enter [_h0, hk] using [subst_isIntCell, subst_entry,
        GaussianPolynomialDeterminantTerms.subst_stage, subst_characteristicTable]
      have hz := le_antisymm (Order.le_of_lt_succ hk) (zero_le _)
      ipra_rw [hz, stage_zero] using [subst_entry]
      exact isIntCell_congr (singleton_lookup _).eqSymm isIntCell_qone
    · simp only [S, formula_stageCheck, subst_stageProg, Syn.subst_var, Syn.repl_zero,
        subst_repl_shift]
      ipra_step [ih] with [hA] using [subst_stageProg, subst_intTable]
      unfold stageProg
      ipra_enter [hsucc] with [ih, hA] using [subst_stageProg, subst_intTable]
      ipra_scope r sh Δ shifting [A, m, w]
      have hrm : Δ ⊢[PRAAx] lt r m' := hsucc
      have ih' : Δ ⊢[PRAAx] intList (stage (characteristicTable A' m') m' one w' r) (succ r) :=
        ih.impE (le_of_lt hrm)
      have ihEq : Δ ⊢[PRAAx] intList
          (stage (characteristicTable A' m') m' one w' r) (succ (r * one)) :=
        intList_congr_len ih' (congrSucc (Common.mul_one_right r).eqSymm)
      unfold intList
      ipra_enter [hk] with [ihEq, hA, hrm] using [subst_intList, subst_isIntCell,
        subst_entry, GaussianPolynomialDeterminantTerms.subst_stage, subst_characteristicTable,
        subst_intTable]
      ipra_scope k sh2 Δ2
      have hdig : Δ2 ⊢[PRAAx] lt (digit (sh2 m') (sh2 w') (sh2 r)) (sh2 m') :=
        digit_bound _ _ _ hrm
      have hr1 : Δ2 ⊢[PRAAx] (sh2 r * one + one) ≐ (sh2 r).succ :=
        (congrAdd (Common.mul_one_right (sh2 r)) (.eqRefl one)).eqTrans
          ((add_succ _ _).eqTrans (congrSucc (add_zero _)))
      have hk' : Δ2 ⊢[PRAAx] le k (sh2 r * one + one) :=
        le_congr (.eqRefl _) hr1.eqSymm (Order.le_of_lt_succ hk)
      have hfList : Δ2 ⊢[PRAAx] intList
          (GaussianPolynomialDeterminantTerms.factor (characteristicTable (sh2 A') (sh2 m'))
            (sh2 m') (sh2 w') (sh2 r)) (succ one) := by
        unfold intList
        ipra_enter [hi] with [hA, hdig, hrm] using [subst_isIntCell, subst_entry, subst_intTable]
        have hf := table_lookup_at (Syn.shift (sh2 A')) (Syn.shift (sh2 m'))
          (digit (Syn.shift (sh2 m')) (Syn.shift (sh2 w')) (Syn.shift (sh2 r)))
          (Syn.shift (sh2 r)) hdig hrm
        exact isIntCell_congr (Foundations.SequenceComposition.entry_congr hf.eqSymm (.eqRefl _))
          (isIntCell_cellPoly hA hdig hrm hi)
      ipra_rw [stage_succ] using [subst_entry]
      exact isIntCell_product_entry ihEq hfList hk'
  have out : Γ ⊢[PRAAx] stageProg A m w r := by ipra_elim all at r using [subst_stageProg]
  exact out.impE hr

theorem isIntCell_polynomial (hA : Γ ⊢[PRAAx] intTable A m) (hj : Γ ⊢[PRAAx] le j m) :
    Γ ⊢[PRAAx] isIntCell (entry (polynomial A m) j) := by
  have hj' : Γ ⊢[PRAAx] le j (m * one) := le_congr (.eqRefl _) (Common.mul_one_right m).eqSymm hj
  refine isIntCell_congr (coefficient_leibniz (characteristicTable A m) m one j hj').eqSymm ?_
  refine isIntCell_sum _ _ _ ?_
  ipra_enter [ht] with [hA, hj] using [subst_isIntCell, subst_entry, subst_intTable]
  ipra_scope t sh Δ shifting [A, m, j]
  refine isIntCell_congr (coefficient_body_at _ _ _ t j').eqSymm ?_
  refine isIntCell_qmul (isIntCell_signPoint m' (wordCode m' t)) ?_
  exact intList_at (isIntCell_stage (wordCode m' t) m' hA (le_refl m'))
    ((succ_monus_succ _ _).eqTrans hj)

private def rhIntProg (P A m r t : PTm n) : Fm PTm n :=
  le t r ⟶ intTable (rightHorner P A m t) m

private def rhIntCheck (P A m r t : PTm n) : BFm n :=
  .imp (.le t r) (.all m (.all (Syn.shift m)
    (isIntCellB (cell (Syn.shift (Syn.shift (rightHorner P A m t))) (var 1) (var 0)))))

private theorem formula_rhIntCheck (P A m r t : PTm n) :
    formula (rhIntCheck P A m r t) = rhIntProg P A m r t := rfl

ipra_subst rhIntProg [subst_intTable, subst_rightHorner]

theorem isIntCell_rightHorner (r : PTm n) (hA : Γ ⊢[PRAAx] intTable A m)
    (hP : Γ ⊢[PRAAx] intList P r) :
    Γ ⊢[PRAAx] intTable (rightHorner P A m r) m := by
  let S := rhIntCheck (Syn.shift P) (Syn.shift A) (Syn.shift m) (Syn.shift r) (var 0)
  have all : Γ ⊢[PRAAx] Fm.all (rhIntProg (Syn.shift P) (Syn.shift A) (Syn.shift m) (Syn.shift r) (var 0)) := by
    change Γ ⊢[PRAAx] Fm.all (formula S)
    apply Foundations.BoundedSyntaxInduction.induction S
    · simp only [S, formula_rhIntCheck, subst_rhIntProg, Syn.subst_var, Syn.inst_zero,
        Syn.subst_inst_shift]
      unfold rhIntProg
      ipra_enter [_h0, hi, hj] using [subst_rightHorner, subst_isIntCell, subst_cell]
      ipra_rw [rightHorner_zero] using [subst_cell]
      exact isIntCell_congr (zeroTable_lookup _ _ _ hi hj).eqSymm isIntCell_qzero
    · simp only [S, formula_rhIntCheck, subst_rhIntProg, Syn.subst_var, Syn.repl_zero,
        subst_repl_shift]
      ipra_step [ih] with [hA, hP] using [subst_rhIntProg, subst_intTable, subst_intList]
      unfold rhIntProg
      ipra_enter [hsucc] with [ih, hA, hP] using [subst_rhIntProg, subst_intTable, subst_intList]
      ipra_scope t sh Δ shifting [P, A, m, r]
      have hlt : Δ ⊢[PRAAx] lt t r' := hsucc
      have ih' := ih.impE (le_of_lt hlt)
      ipra_enter [hi, hj] with [ih', hlt, hA, hP] using
        [subst_intTable, subst_intList, subst_rightHorner, subst_isIntCell, subst_cell]
      ipra_scope [i, j] sh2 Δ2
      ipra_rw [rightHorner_succ] using [subst_cell]
      refine isIntCell_congr (rightHornerStep_lookup _ _ _ _ _ _ _ hi hj).eqSymm ?_
      refine isIntCell_qadd ?_ (isIntCell_qmul (isIntCell_delta i j) (intList_at hP hlt))
      refine isIntCell_congr (product_lookup _ _ _ i j hi hj).eqSymm (isIntCell_sum _ _ _ ?_)
      ipra_enter [hu] with [ih', hA, hi, hj] using [subst_scalarData, subst_isIntCell]
      refine isIntCell_congr (scalar_body_at _ _ _ _ _).eqSymm ?_
      exact isIntCell_qmul (intTable_at ih' hi hu) (intTable_at hA hu hj)
  have out : Γ ⊢[PRAAx] rhIntProg P A m r r := by ipra_elim all at r using [subst_rhIntProg]
  exact out.impE (le_refl r)

#print axioms intList_at
#print axioms intTable_at
#print axioms isIntCell_delta
#print axioms isIntCell_signPoint
#print axioms isIntCell_product_entry
#print axioms isIntCell_stage
#print axioms isIntCell_polynomial
#print axioms isIntCell_rightHorner

end LeanProofs.IPRA.Analysis.GaussianCharacteristicVariation
