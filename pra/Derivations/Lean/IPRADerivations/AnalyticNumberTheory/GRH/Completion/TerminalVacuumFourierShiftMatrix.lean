import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumFourierTorsionCoordinate
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumCyclotomicAffineRows
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumQuadraticSourceRows

/-! Store the literal shifted coefficients as scalar rows in the
same descending order used by the multiplication-matrix trace. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumFourierShiftMatrix

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence sequence_length sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length entry_congr)
open GaussianPolynomialMonicCompanion (rowShape)
open GaussianRationalHorner (qmul)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr)
open RationalGaussianEmbedding (embed subst_embed)
open RationalGaussianRealPart (embedBody)
open TerminalVacuumCyclotomicAffineRows (embedded_entry)
open TerminalVacuumCyclotomicEvaluation (coefficient_at coeffBody)
open TerminalVacuumFourierShiftRows (sourceData rationalBody powerRow subst_powerRow)
open TerminalVacuumFourierTorsionCoordinate (exactCoordinate)
open TerminalVacuumQuadraticCoordinate (coeffDatum matrixValue specialized_eq)
open TerminalVacuumQuadraticSourceRows (scalarRow subst_scalarRow)
open TerminalVacuumZetaCoordinate (coordinate exactBody subst_arithmetic numerator)
open TerminalVacuumZetaCoordinateLinear (coordinate_linear)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def tableBody (s : Bool) : PTm 2 :=
  scalarRow (inst2 (rationalBody s) (powerRow (fstT (var 1)) (var 0)) (sndT (var 1)))

def table (s : Bool) (P x : PTm n) := sequence (tableBody s) (phi P) (pairT P x)

ipra_subst table [phi,subst_ap2]

private theorem table_row (s : Bool) (P x i : PTm n) (hi : Γ ⊢[PRAAx] lt i (phi P)) :
    Γ ⊢[PRAAx] entry (table s P x) i ≐ scalarRow (inst2 (rationalBody s) (powerRow P i) x) := by
  refine (sequence_decode (tableBody s) hi).eqTrans ?_
  change Γ ⊢[PRAAx] Syn.subst ![i,pairT P x] (tableBody s) ≐ _
  simp only [tableBody,subst_scalarRow,subst_inst2,subst_powerRow,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_congr (scalarRow (inst2 (rationalBody s) (powerRow (var 0) (var 1)) (var 2)) : PTm 3)
    with [fst_pair P x,.eqRefl i,snd_pair P x] using [subst_scalarRow,subst_powerRow]

theorem table_shape (s : Bool) (P x : PTm n) : Γ ⊢[PRAAx] rowShape (table s P x) (phi P) zero := by
  unfold rowShape
  ipra_enter [hi] using [subst_table,subst_length,subst_entry,phi,subst_ap2]
  ipra_scope i sh Δ
  exact (congrFst (table_row s (sh P) (sh x) i hi)).eqTrans (sequence_length _ _ _)

private theorem table_entry (s : Bool) (P x i : PTm n) (hi : Γ ⊢[PRAAx] lt i (phi P)) :
    Γ ⊢[PRAAx] entry (entry (table s P x) i) zero ≐ inst2 (rationalBody s) (powerRow P i) x := by
  refine (entry_congr (table_row s P x i hi) (.eqRefl zero)).eqTrans ?_
  simpa only [scalarRow,inst2,Syn.subst_var,Matrix.cons_val_one,Matrix.cons_val_zero,one] using
    (sequence_decode (Γ := Γ) (var 1) (x := inst2 (rationalBody s) (powerRow P i) x) (Common.one_le_succ zero))

theorem coefficient_read (s : Bool) (P x i : PTm n) (hi : Γ ⊢[PRAAx] lt i (phi P))
    (hP : Γ ⊢[PRAAx] le one P) :
    Γ ⊢[PRAAx] inst2 (embedBody (rationalBody s)) i x ≐ inst2 coeffBody i (coeffDatum (table s P x) P) := by
  let k := powerRow P i
  have degree : Γ ⊢[PRAAx] le one (phi P) :=
    le_congr (.eqRefl _) (CyclotomicExactDegree.cyclotomic_degree_phi P hP)
      (CyclotomicCompositeValues.phi_degree_positive P hP)
  have less : Γ ⊢[PRAAx] lt k (phi P) :=
    lt_congr (.eqRefl _) (Common.pos_of_one_le degree).eqSymm
      (Order.lt_succ_of_le (Common.monus_le_self (pred (phi P)) i))
  have i_le : Γ ⊢[PRAAx] le i (pred (phi P)) := Order.le_of_lt_succ
    (lt_congr (.eqRefl _) (Common.pos_of_one_le degree) hi)
  have reverse := Common.monus_monus_of_le i_le
  have read := (table_entry s P x k less).eqTrans (congrInst2 (rationalBody s) reverse (.eqRefl x))
  have right := (coefficient_at (Γ := Γ) (TerminalVacuumCyclotomicEmbeddingTrace.coefficients (table s P x) P)
    (pred (phi P)) i).eqTrans ((embedded_entry (table s P x) (phi P) k less).eqTrans
      (RationalGaussianEmbedding.embed_congr read))
  simpa only [embedBody,inst2,subst_embed,coeffDatum,TerminalVacuumCyclotomicEmbeddingTrace.degree] using right.eqSymm

private theorem coordinate_matrix_row (s : Bool) (P x k : PTm n) (hP : Γ ⊢[PRAAx] le one P) :
    Γ ⊢[PRAAx] coordinate (embedBody (rationalBody s)) P k (phi P) x ≐
      coordinate coeffBody P k (phi P) (coeffDatum (table s P x) P) := by
  unfold coordinate
  refine qmul_congr (.eqRefl _) ?_
  unfold numerator
  ipra_qsum_congr [hi] with [hP] using [phi,subst_ap2,subst_table,TerminalVacuumQuadraticCoordinate.subst_coeffDatum,
    TerminalVacuumZetaCoordinate.subst_data]
  ipra_scope i sh Δ
  let P' := sh P
  let x' := sh x
  let k' := sh k
  have cell (f : PTm 2) (y : PTm (n+1)) : Δ ⊢[PRAAx] inst2 (exactBody f) i (TerminalVacuumZetaCoordinate.data P' k' y) ≐
      qmul (inst2 f i y) (TerminalVacuumZetaCoordinate.arithmetic P' k' i) := by
    ipra_eval [exactBody,TerminalVacuumZetaCoordinate.data,subst_arithmetic]
    exact qmul_congr (congrInst2 f (.eqRefl _) (snd_pair _ _)) (.eqRefl _)
  exact (cell (embedBody (rationalBody s)) x').eqTrans
    ((qmul_congr (coefficient_read s P' x' i hi hP) (.eqRefl _)).eqTrans (cell coeffBody _).eqSymm)

/-- The shifted frame coordinate is the actual relative matrix trace
on the two stored scalar coefficient tables. -/
theorem matrix_coordinate (b k w x : PTm n) (hk : Γ ⊢[PRAAx] le k (succ b)) :
    let P := succ b
    Γ ⊢[PRAAx] exactCoordinate P k (phi P) w x ≐
      matrixValue (table false P x) (table true P x) P k w := by
  intro P
  have hP := Common.one_le_succ (Γ := Γ) b
  let G := table false P x
  let H := table true P x
  have left := coordinate_linear (Γ := Γ) (embedBody (rationalBody false)) (embedBody (rationalBody true)) P k (phi P) w x x
  have right := coordinate_linear (Γ := Γ) coeffBody coeffBody P k (phi P) w (coeffDatum G P) (coeffDatum H P)
  have read := qadd_congr (coordinate_matrix_row false P x k hP)
    (qmul_congr (.eqRefl w) (coordinate_matrix_row true P x k hP))
  exact left.eqTrans (read.eqTrans (right.eqSymm.eqTrans
    (specialized_eq b G H k w (table_shape false P x) (table_shape true P x) hk)))

/-- The same M·P³ denominator applies to the multiplication-matrix
trace of the selected Fourier translate. -/
theorem matrix_torsion (b M X G Z j k w : PTm n) (hM : Γ ⊢[PRAAx] le one M)
    (hk : Γ ⊢[PRAAx] le k (succ b)) :
    let P := succ b
    let x := sourceData M P X G Z j
    Γ ⊢[PRAAx] matrixValue (table false P x) (table true P x) P k w ≐
      TerminalVacuumFourierTorsionCoordinate.specialize P k (phi P) w x
        (TerminalVacuumFourierShiftRows.torsionDenominator M P) := by
  intro P x
  exact (matrix_coordinate b k w x hk).eqSymm.eqTrans
    (TerminalVacuumFourierTorsionCoordinate.torsion_at_translate M P X G Z j k w hM (Common.one_le_succ b))

#print axioms coefficient_read
#print axioms matrix_coordinate
#print axioms matrix_torsion

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumFourierShiftMatrix
