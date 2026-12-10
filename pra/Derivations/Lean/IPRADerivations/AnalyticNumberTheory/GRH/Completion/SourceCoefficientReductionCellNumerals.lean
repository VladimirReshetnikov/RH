import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SourceCoefficientReductionCellDiagram
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Products.TerminalSourceOriginalFibreCoverage
import Batteries.Tactic.OpenPrivate

/-!
# The cell diagram at numerals is the coded source diagram

For an externally fixed prefix diagram `A` with a certified profile `B`, whose colour fibres are
enumerated in increasing order of the global row (`IncreasingFibres A`), the primitive recursive
cell diagram at the row count of `A` and the packed height ordinal of `B` is the same code as
`TerminalSourceDiagram.sourceDiagramCode A`, and its fibre table is the same code as
`TerminalSourceDiagramPairedRows.sourceFibreRows A`:

* `cell_diagram_at_numerals`, `cell_fibres_at_numerals`.

These are closed derivations indexed by the Lean data. The hypothesis on the order of the fibres
is necessary: the cell diagram lists every fibre in increasing order, and a diagram with another
enumeration has a different code.

The module reads the private definitions of the two host encoders through `open private`; no
existing module is changed.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceCoefficientReductionCellNumerals

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (naturalTerms)
open LeanProofs.IPRA.Analysis.GaussianRationalFiberVandermonde (tableBody rowBody table_body_at row_body_at)
open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm formula)
open LeanProofs.IPRA.Foundations.FilteredEnumerationCode (count data values values_at list_lookup)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence stack stack_zero stack_succ)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.Foundations.NumeralPrimes (num_lt)
open StandardBoundedNumerals (prove_bounded_at_numerals)
open SourceCoefficientReductionCellDiagram
  (cellFibres cellFibresBody cell_fibres_body_at labelBody prefixWord cellColumn cellColumnBody
    cell_column_body_at cellDiagram)
open SourceCoefficientReductionFibre
  (colourMask colourData fibreSize fibreRows fibre_size_zero fibre_size_succ_of_colour
    fibre_size_succ_of_other fibre_row_listed)
open TerminalBorderingColumns (input_height_at)
open TerminalFillingProductAction (columnData)
open TerminalRecursiveSourceFamily (value rowColour columnColour)
open TerminalSignedTableReading (vectorCode)
open TerminalSourceComputedMarkingLayout (computed_marking_height)
open TerminalSourceDiagram (PrefixDiagram Assignment sourceDiagramCode coded_height_at)
open TerminalSourceDiagramComputedRows (CertifiedProfile)
open TerminalSourceDiagramPairedRows (sourceFibreRows)
open TerminalSourceFamilyRowBounds (tableRowHeight)
open TerminalSourceFamilyShapeReading
  (packedShape packedHeight packed_columns packed_row_colours packed_column_colours)
open TerminalSourceFamilyTable (columns rowColours columnColours)

open private vectorStack from
  IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Comparison.TerminalSignedTableReading
open private prefixOrdinals labelMatrix codedFactor from
  IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Geometry.TerminalSourceDiagram
open private fibreWord from
  IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Geometry.TerminalSourceDiagramPairedRows

/-! ## Vector codes and sequence codes -/

section Codes

variable {k : ℕ} {Γ : List (Fm PTm k)}

/-- A host vector code is the sequence code of any program that computes its entries. -/
theorem vector_eq_sequence {N : ℕ} (v : Fin N → PTm k) (f : PTm 2) (x : PTm k)
    (h : ∀ i : Fin N, Γ ⊢[PRAAx] v i ≐ inst2 f (num i.val) x) :
    Γ ⊢[PRAAx] vectorCode v ≐ sequence f (num N) x := by
  have sameStack : ∀ (M : ℕ) (u : Fin M → PTm k),
      (∀ i : Fin M, Γ ⊢[PRAAx] u i ≐ inst2 f (num i.val) x) →
        (Γ ⊢[PRAAx] vectorStack M u ≐ stack f (num M) x) := by
    intro M
    induction M with
    | zero => exact fun _ _ => (stack_zero f x).eqSymm
    | succ M ih =>
      intro u hu
      exact (congrPairT (hu (Fin.last M)) (ih (fun i => u i.castSucc) (fun i => hu i.castSucc))).eqTrans
        (by simpa [num] using (stack_succ f (num M) x).eqSymm)
  exact congrPairT (.eqRefl _) (sameStack N v h)

theorem sequence_congr (f : PTm 2) {N N' x x' : PTm k} (hN : Γ ⊢[PRAAx] N ≐ N')
    (hx : Γ ⊢[PRAAx] x ≐ x') : Γ ⊢[PRAAx] sequence f N x ≐ sequence f N' x' := by
  ipra_congr (sequence f (var 0) (var 1) : PTm 2) with [hN, hx]

/-- The word of the first `h` ordinals, in the two encodings. -/
theorem prefix_word_at_numeral (h : ℕ) (H : PTm k) (hH : Γ ⊢[PRAAx] H ≐ num h) :
    Γ ⊢[PRAAx] prefixWord H ≐ vectorCode fun i : Fin h => (num i.val : PTm k) :=
  (sequence_congr (var 0) hH (.eqRefl zero)).eqTrans
    (vector_eq_sequence _ (var 0) zero (fun i => by simpa [inst2] using Prf.eqRefl (num i.val))).eqSymm

/-- The square label matrix of a fibre word whose entries are the given numerals, in the two
encodings. -/
theorem label_matrix_at_numeral (d : ℕ) (g : Fin d → ℕ) (V M : PTm k)
    (hV : ∀ r : Fin d, Γ ⊢[PRAAx] entry V (num r.val) ≐ num (g r)) (hM : Γ ⊢[PRAAx] M ≐ num d) :
    Γ ⊢[PRAAx] SourceCoefficientReductionCellDiagram.labelMatrix V M ≐
      vectorCode fun r : Fin d => vectorCode fun c : Fin d => (pairT (num (g r)) (num c.val) : PTm k) := by
  refine (sequence_congr (tableBody labelBody) hM (congrPairT hM (.eqRefl V))).eqTrans
    (vector_eq_sequence _ (tableBody labelBody) (pairT (num d) V) (fun r => ?_)).eqSymm
  refine Prf.eqTrans ?_ (table_body_at labelBody (num d) V (num r.val)).eqSymm
  refine vector_eq_sequence _ (rowBody labelBody) (pairT (num r.val) V) (fun c => ?_)
  refine Prf.eqTrans ?_ (row_body_at labelBody V (num r.val) (num c.val)).eqSymm
  simpa [labelBody] using (congrPairT (hV r) (.eqRefl (num c.val))).eqSymm

end Codes

/-! ## Counting the rows of a colour -/

variable {Row Colour : Type} {n m : ℕ} {colour : Row → Colour} {colourAt : Fin m → Colour}
variable {A : PrefixDiagram Row Colour n m colour colourAt}

/-- The global row of a local fibre ordinal. -/
def fibreGlobal (A : PrefixDiagram Row Colour n m colour colourAt) (j : Fin m)
    (r : Fin (A.dimensions j)) : ℕ :=
  (A.enumeration (A.fibre j r).val).val

/-- Every colour fibre is enumerated in increasing order of the global row. -/
def IncreasingFibres (A : PrefixDiagram Row Colour n m colour colourAt) : Prop :=
  ∀ j : Fin m, StrictMono (fibreGlobal A j)

/-- The number of rows below `X` whose packed colour is the colour of column `j`. -/
def classCount (B : CertifiedProfile A) (j : Fin m) (X : ℕ) : ℕ :=
  ((Finset.range X).filter fun a => rowColour B.shape a = columnColour B.shape j.val).card

private theorem class_iff (B : CertifiedProfile A) (j : Fin m) (a : Fin n) :
    rowColour B.shape a.val = columnColour B.shape j.val ↔ colour (A.enumeration.symm a) = colourAt j := by
  have h := B.fibre_test (j.cast B.columns_eq.symm) a
  rwa [show (j.cast B.columns_eq.symm).cast B.columns_eq = j from Fin.ext rfl] at h

private theorem fibre_global_lt (j : Fin m) (r : Fin (A.dimensions j)) : fibreGlobal A j r < n :=
  (A.enumeration (A.fibre j r).val).isLt

private theorem class_global (B : CertifiedProfile A) (j : Fin m) (r : Fin (A.dimensions j)) :
    rowColour B.shape (fibreGlobal A j r) = columnColour B.shape j.val :=
  (class_iff B j _).2 (by rw [A.enumeration.symm_apply_apply]; exact (A.fibre j r).property)

private theorem class_filter (B : CertifiedProfile A) (j : Fin m) (X : ℕ) (hX : X ≤ n) :
    ((Finset.range X).filter fun a => rowColour B.shape a = columnColour B.shape j.val) =
      (Finset.univ.filter fun r : Fin (A.dimensions j) => fibreGlobal A j r < X).image (fibreGlobal A j) := by
  ext a
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨below, hc⟩
    exact ⟨(A.fibre j).symm ⟨A.enumeration.symm ⟨a, Nat.lt_of_lt_of_le below hX⟩,
        (class_iff B j ⟨a, Nat.lt_of_lt_of_le below hX⟩).1 hc⟩,
      by simpa [fibreGlobal] using below, by simp [fibreGlobal]⟩
  · rintro ⟨r, below, rfl⟩
    exact ⟨below, class_global B j r⟩

private theorem class_count_at_global (B : CertifiedProfile A) (mono : IncreasingFibres A) (j : Fin m)
    (r : Fin (A.dimensions j)) : classCount B j (fibreGlobal A j r) = r.val := by
  rw [classCount, class_filter B j _ (fibre_global_lt j r).le, Finset.card_image_of_injective _ (mono j).injective]
  convert Fin.card_Iio r
  ext s
  simp [(mono j).lt_iff_lt]

/-! ## The fibre terms at numerals -/

private theorem colour_decision (B : CertifiedProfile A) (j : Fin m) (X : ℕ) :
    let S := packedShape B.shape
    (rowColour B.shape X = columnColour B.shape j.val →
        (([] : List (Fm PTm 0)) ⊢[PRAAx] entry (rowColours S) (num X) ≐ entry (columnColours S) (num j.val))) ∧
      (rowColour B.shape X ≠ columnColour B.shape j.val →
        (([] : List (Fm PTm 0)) ⊢[PRAAx]
          neg (entry (rowColours S) (num X) ≐ entry (columnColours S) (num j.val)))) := by
  intro S
  let L := entry (rowColours S) (num X)
  let R := entry (columnColours S) (num j.val)
  have left : value L = rowColour B.shape X :=
    StandardArithmetic.eval_eq Assignment (entry_congr (packed_row_colours B.shape) (.eqRefl (num X)))
  have right : value R = columnColour B.shape j.val :=
    StandardArithmetic.eval_eq Assignment (entry_congr (packed_column_colours B.shape) (.eqRefl (num j.val)))
  have empty : (fun i => num (Assignment i) : Fin 0 → PTm 0) = var := funext fun i => i.elim0
  exact
    ⟨fun same => by
      simpa [empty, formula] using
        prove_bounded_at_numerals (.eq L R) Assignment (left.trans (same.trans right.symm)),
     fun other => by
      simpa [empty, formula] using
        prove_bounded_at_numerals (.not (.eq L R)) Assignment fun h => other (left.symm.trans (h.trans right))⟩

/-- The fibre size term at numerals is the number of rows of the colour. -/
theorem fibre_size_at_numeral (B : CertifiedProfile A) (j : Fin m) (X : ℕ) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx]
      fibreSize (packedShape B.shape) (num X) (num j.val) ≐ num (classCount B j X) := by
  induction X with
  | zero =>
    rw [show classCount B j 0 = 0 by simp [classCount]]
    exact fibre_size_zero _ _
  | succ X ih =>
    by_cases hc : rowColour B.shape X = columnColour B.shape j.val
    · rw [show classCount B j (X + 1) = classCount B j X + 1 by
        rw [classCount, Finset.range_add_one, Finset.filter_insert, if_pos hc,
          Finset.card_insert_of_notMem (by simp)]; rfl]
      exact (fibre_size_succ_of_colour _ (num X) (num j.val) ((colour_decision B j X).1 hc)).eqTrans (congrSucc ih)
    · rw [show classCount B j (X + 1) = classCount B j X by
        rw [classCount, Finset.range_add_one, Finset.filter_insert, if_neg hc]; rfl]
      exact (fibre_size_succ_of_other _ (num X) (num j.val) ((colour_decision B j X).2 hc)).eqTrans ih

private theorem fibre_size_total (B : CertifiedProfile A) (mono : IncreasingFibres A) (j : Fin m) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx]
      fibreSize (packedShape B.shape) (num n) (num j.val) ≐ num (A.dimensions j) := by
  have total : classCount B j n = A.dimensions j := by
    rw [classCount, class_filter B j n le_rfl, Finset.card_image_of_injective _ (mono j).injective,
      Finset.filter_true_of_mem fun s _ => fibre_global_lt j s, Finset.card_univ, Fintype.card_fin]
  exact total ▸ fibre_size_at_numeral B j n

/-- The fibre list term at numerals lists the global rows of the fibre of the diagram. -/
theorem fibre_row_at_numeral (B : CertifiedProfile A) (mono : IncreasingFibres A) (j : Fin m)
    (r : Fin (A.dimensions j)) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx]
      entry (fibreRows (packedShape B.shape) (num n) (num j.val)) (num r.val) ≐ num (fibreGlobal A j r) :=
  (entry_congr (.eqRefl _) (class_count_at_global B mono j r ▸ fibre_size_at_numeral B j (fibreGlobal A j r)).eqSymm).eqTrans
    (fibre_row_listed (Γ := []) (packedShape B.shape) (num n) (num j.val) (num (fibreGlobal A j r))
      (num_lt (fibre_global_lt j r)) ((colour_decision B j (fibreGlobal A j r)).1 (class_global B j r))).andE₂

/-! ## The two codes -/

/-- The fibre table of the cell at the row count of the diagram is the coded fibre table of the
diagram. -/
theorem cell_fibres_at_numerals (B : CertifiedProfile A) (mono : IncreasingFibres A) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] cellFibres (packedShape B.shape) (num n) ≐ sourceFibreRows A := by
  let S := packedShape B.shape
  have width : ([] : List (Fm PTm 0)) ⊢[PRAAx] columns S ≐ num m := by
    rw [← B.columns_eq]; exact packed_columns B.shape
  refine (sequence_congr cellFibresBody width (.eqRefl _)).eqTrans
    (vector_eq_sequence _ cellFibresBody (pairT S (num n)) (fun j => ?_)).eqSymm
  let p : PTm 0 := colourData S (num j.val)
  refine Prf.eqTrans ?_ (cell_fibres_body_at S (num n) (num j.val)).eqSymm
  refine Prf.eqSymm ((sequence_congr (values colourMask) (fibre_size_total B mono j) (.eqRefl _)).eqTrans
    (vector_eq_sequence _ (values colourMask) (data (num n) p) (fun r => ?_)).eqSymm)
  have live := lt_congr (.eqRefl _) (fibre_size_total B mono j).eqSymm (num_lt r.isLt)
  exact (fibre_row_at_numeral B mono j r).eqSymm.eqTrans
    ((list_lookup colourMask (num n) p (num r.val) live).eqTrans
      (values_at colourMask (num r.val) (num n) p).eqSymm)

/-- The diagram of the cell at the row count of the diagram and the packed height ordinal of the
profile is the coded source diagram. -/
theorem cell_diagram_at_numerals (B : CertifiedProfile A) (mono : IncreasingFibres A) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx]
      cellDiagram (packedShape B.shape) (num n) (packedHeight B.shape B.heights) ≐ sourceDiagramCode A := by
  let S := packedShape B.shape
  let c := packedHeight B.shape B.heights
  have width : ([] : List (Fm PTm 0)) ⊢[PRAAx] columns S ≐ num m := by
    rw [← B.columns_eq]; exact packed_columns B.shape
  refine (sequence_congr cellColumnBody width (.eqRefl _)).eqTrans
    (vector_eq_sequence _ cellColumnBody (pairT S (pairT (num n) c)) (fun j => ?_)).eqSymm
  refine Prf.eqTrans ?_ (cell_column_body_at S (num n) c (num j.val)).eqSymm
  have hdim := fibre_size_total B mono j
  have hh : ([] : List (Fm PTm 0)) ⊢[PRAAx] tableRowHeight S c (num j.val) ≐ num (A.heights j) :=
    (input_height_at _ _ _ _ _ _).eqSymm.eqTrans
      ((computed_marking_height B 0 j).eqSymm.eqTrans (coded_height_at A j))
  have hE : ([] : List (Fm PTm 0)) ⊢[PRAAx] _ ≐ labelMatrix A j :=
    label_matrix_at_numeral (A.dimensions j) (fibreGlobal A j) _ _ (fibre_row_at_numeral B mono j) hdim
  have hP : ([] : List (Fm PTm 0)) ⊢[PRAAx] _ ≐ prefixOrdinals (A.heights j) :=
    prefix_word_at_numeral (A.heights j) _ hh
  refine Prf.eqSymm (by
    unfold cellColumn codedFactor
    ipra_congr (columnData (var 0) zero (var 1) (var 2) (var 3) (var 4) : PTm 5) with [hE, hP, hP, hdim, hh])

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceCoefficientReductionCellNumerals
