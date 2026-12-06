import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Rows.TerminalRowVaryingSupport
import IPRADerivations.Analysis.RationalArithmetic.Spans.RankAndAnnihilators.GaussianRationalPrefixSpanRankBound
import IPRADerivations.Core.BinderTactics

/-!
# Ambient support cuts in a presented coordinate frame

Restrict the ambient row table to the first `N` coordinates. The
rejected subset is chosen in the restricted table, while the cuts
and their weights are computed on the ambient table.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRowCoordinateSupport

open_ipra exports
open TerminalRowRejectedMask
  (rejectedMask subst_rejectedMask rejected_mask_rows_member rejected_mask_bound rejected_mask_omission_at)
open TerminalRowSupportMinimum
  (maskedRows subst_maskedRows retained_cases masked_row_retained masked_row_omitted zero_row_at
    eligible masked_rows_shape omega subst_omega omittedBody omitted_body_at omittedWeight omega_le_omitted)
open TerminalRowMinor (rowSelectionTable subst_rowSelectionTable)
open TerminalRowMultiplicity (digitRows subst_digitRows)
open TerminalRowSpanWeight (validityData)
open TerminalRowSpanMass (extensionRowMass row_sum_le_extension_mass rowMassLower extension_bounds_of_row_mass_lower)
open TerminalRowRankInduction (path_extension_product_bound)
open TerminalRowExtensionBound (selectionData)
open TerminalRowMinorSupport (minorSupportWeightB)
open LeanProofs.IPRA.Foundations.RuntimePermutationFactorialBound (factorial)
open LeanProofs.IPRA.Analysis.GaussianRationalFiberVandermonde
  (table table_lookup table_row table_length table_row_length subst_table row subst_row)
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell subst_cell)
open LeanProofs.IPRA.Analysis.GaussianRationalRowElimination (shape subst_shape)
open LeanProofs.IPRA.Analysis.GaussianRationalRowSpan (membership subst_membership membership_at)
open LeanProofs.IPRA.Analysis.GaussianRationalSpanRankBound (rowsInSpan)
open LeanProofs.IPRA.Analysis.GaussianRationalPrefixSpanRankBound (rank_le_prefix_span)
open LeanProofs.IPRA.Analysis.GaussianRationalValueEquality
  (recode_equal_of_equal_values equal_values_of_recode_equal)
open LeanProofs.IPRA.Analysis.GaussianTranslatedNonconstant (recode_congr)
open LeanProofs.IPRA.Analysis.GaussianSuperellipticSubspaceFromSpan (hasCoefficients subst_hasCoefficients)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length entry_congr)

set_option autoImplicit false

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def coordinateBody : PTm 3 := cell (var 2) (var 0) (var 1)

/-- The table obtained by keeping the first `N` columns of the ambient rows. -/
def coordinateTable (B b N : PTm n) : PTm n := table coordinateBody b N B

ipra_subst coordinateTable [subst_table]

/-- The corresponding row program produces just the selected coordinates. -/
def coordinateRow (B i N : PTm n) : PTm n := row coordinateBody N B i

ipra_subst coordinateRow [subst_row]

/-- A row of the first-coordinate table is the checked coordinate row. -/
theorem coordinate_row_at (B b N i : PTm n) (hi : Γ ⊢[PRAAx] lt i b) :
    Γ ⊢[PRAAx] entry (coordinateTable B b N) i ≐ coordinateRow B i N :=
  table_row coordinateBody b N B i hi

/-- The coordinate presentation reads the unmodified ambient cell. -/
theorem coordinate_at (B b N : PTm n) {i j : PTm n}
    (hi : Γ ⊢[PRAAx] lt i b) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] cell (coordinateTable B b N) i j ≐ cell B i j := by
  refine (table_lookup coordinateBody b N B i j hi hj).eqTrans ?_
  simp only [coordinateBody, subst_cell, Syn.subst_var, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  exact .eqRefl _

/-- The first-coordinate cut is always of the declared rectangular shape. -/
theorem coordinate_shape (B b N : PTm n) : Γ ⊢[PRAAx] shape (coordinateTable B b N) b N :=
  .andI (table_length _ _ _ _) (by ipra_enter [hi]; exact table_row_length _ _ _ _ (var 0) hi)

private theorem masked_coordinate_at (B b V N m : PTm n) {i j : PTm n}
    (hNV : Γ ⊢[PRAAx] le N V) (hi : Γ ⊢[PRAAx] lt i b) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] cell (maskedRows B b V m) i j ≐ cell (maskedRows (coordinateTable B b N) b N m) i j := by
  let A := coordinateTable B b N
  refine .orE (retained_cases m i) ?_ ?_
  · have ambient := entry_congr (masked_row_omitted B b V m i hi.wk Prf.hyp0) (.eqRefl j)
    have restricted := entry_congr (masked_row_omitted A b N m i hi.wk Prf.hyp0) (.eqRefl j)
    exact (ambient.eqTrans (zero_row_at V j (lt_of_lt_of_le hj.wk hNV.wk))).eqTrans
      ((restricted.eqTrans (zero_row_at N j hj.wk)).eqSymm)
  · have ambient := entry_congr (masked_row_retained B b V m i hi.wk Prf.hyp0) (.eqRefl j)
    have restricted := entry_congr (masked_row_retained A b N m i hi.wk Prf.hyp0) (.eqRefl j)
    exact ambient.eqTrans ((coordinate_at B b N hi.wk hj.wk).eqSymm.eqTrans restricted.eqSymm)

private def prefixEntriesEqual (u v N : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift N) ⟶ entry (Syn.shift u) (var 0) ≐ entry (Syn.shift v) (var 0))

ipra_subst prefixEntriesEqual [subst_entry, Syn.subst_shift, Syn.shift_subst]

private theorem coefficients_of_prefix (T R N u v : PTm n)
    (same : Γ ⊢[PRAAx] prefixEntriesEqual u v N)
    (h : Γ ⊢[PRAAx] hasCoefficients T R N v) : Γ ⊢[PRAAx] hasCoefficients T R N u := by
  refine .exE h ?_
  ipra_step [witness] with [same]
  refine .exI (var 0) ?_
  simp only [Fm.subst_and, Fm.subst_eq, subst_length, subst_membership,
    Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift]
  refine .andI witness.andE₁ ?_
  ipra_enter [hj] with [hm := witness.andE₂, same]
  refine equal_values_of_recode_equal _ _ ((recode_congr ?_).eqTrans
    (recode_equal_of_equal_values _ _ (membership_at _ _ _ _ _ (var 0) hm hj)))
  ipra_elim same at (var 0) with [hj] using [prefixEntriesEqual]

/-- The first coordinates of every padded ambient row in the rejected mask lie in the prefix span. -/
theorem rejected_ambient_prefix_span (B P b V N R : PTm n)
    (hNV : Γ ⊢[PRAAx] le N V) :
    Γ ⊢[PRAAx] rowsInSpan (maskedRows B b V (rejectedMask (coordinateTable B b N) P b R N))
      (rowSelectionTable (coordinateTable B b N) P R N) b R N := by
  unfold rowsInSpan
  ipra_enter [hi] with [hNV]
  simp only [show ∀ t : PTm n, Syn.subst (fun i => var i.succ) t = Syn.shift t from fun _ => rfl] at hi hNV ⊢
  refine coefficients_of_prefix _ _ _ _
    (entry (maskedRows (coordinateTable (Syn.shift B) (Syn.shift b) (Syn.shift N)) (Syn.shift b) (Syn.shift N)
      (rejectedMask (coordinateTable (Syn.shift B) (Syn.shift b) (Syn.shift N)) (Syn.shift P) (Syn.shift b) (Syn.shift R) (Syn.shift N))) (var 0)) ?_ ?_
  · unfold prefixEntriesEqual
    ipra_enter [hj] with [hNV, hi]
    exact masked_coordinate_at _ _ _ _ _ hNV hi hj
  · ipra_elim (rejected_mask_rows_member _ _ _ _ _) at (var 0) with [hi]

private theorem ambient_codimension (V N R : PTm n)
    (hNV : Γ ⊢[PRAAx] le N V) (hR : Γ ⊢[PRAAx] le R N) :
    Γ ⊢[PRAAx] monus V (monus N R) ≐ R + monus V N := by
  let q := monus N R
  let d := monus V N
  have bound : Γ ⊢[PRAAx] V ≐ (R+d)+q := by
    refine (eq_add_of_le hNV).eqTrans ((congrAdd (eq_add_of_le hR) (.eqRefl d)).eqTrans ?_)
    ipra_ring
  exact (congrMonus bound (zero_add q).eqSymm).eqTrans
    ((monus_add_add (R+d) zero q).eqTrans (monus_zero _))

/-- The rejected mask satisfies the remaining-dimension cut on the ambient table. -/
theorem rejected_ambient_eligible (B P b V N R : PTm n)
    (hB : Γ ⊢[PRAAx] shape B b V) (hNV : Γ ⊢[PRAAx] le N V) (hR : Γ ⊢[PRAAx] le R N) :
    Γ ⊢[PRAAx] eligible B b V (monus N R) (rejectedMask (coordinateTable B b N) P b R N) := by
  let A := coordinateTable B b N
  let m := rejectedMask A P b R N
  let T := rowSelectionTable A P R N
  have bound := rank_le_prefix_span (maskedRows B b V m) T b R N V
    (masked_rows_shape B b V m hB) (rejected_ambient_prefix_span B P b V N R hNV)
  exact le_congr (.eqRefl _) (ambient_codimension V N R hNV hR).eqSymm bound

/-- The original weight data and ambient table travel together through every prefix. -/
def ambientData (B V x : PTm n) : PTm n := pairT B (pairT V x)

ipra_subst ambientData [subst_pairT]

private def ambientPayload (d : PTm n) : PTm n := sndT (sndT (sndT d))

ipra_subst ambientPayload [subst_sndT]

private theorem ambient_payload_at (A B b V N x : PTm n) :
    Γ ⊢[PRAAx] ambientPayload (validityData A b N (ambientData B V x)) ≐ ambientData B V x := by
  let y := ambientData B V x
  let d := validityData A b N y
  have h : Γ ⊢[PRAAx] sndT d ≐ pairT N (pairT A y) := snd_pair b _
  exact (congrSnd ((congrSnd h).eqTrans (snd_pair N (pairT A y)))).eqTrans (snd_pair A y)

/-- Use the original weight data with each row index of the restricted table. -/
def ambientWeightB (w : PTm 2) : PTm 2 := inst2 w (var 0) (sndT (sndT (ambientPayload (var 1))))

theorem ambient_weight_at (w : PTm 2) (A B b V N x i : PTm n) :
    Γ ⊢[PRAAx] inst2 (ambientWeightB w) i (validityData A b N (ambientData B V x)) ≐ inst2 w i x := by
  have h := (congrSnd (ambient_payload_at (Γ := Γ) A B b V N x)).eqTrans (snd_pair B (pairT V x))
  have data := (congrSnd h).eqTrans (snd_pair V x)
  change Γ ⊢[PRAAx] Syn.subst ![i, validityData A b N (ambientData B V x)] (ambientWeightB w) ≐ _
  simp only [ambientWeightB, subst_inst2, subst_ambientPayload, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  exact congrInst2 w (.eqRefl i) data

/-- The extension mass in the coordinate cut is bounded below by the ambient cut. -/
theorem ambient_omega_le_extension_mass (w : PTm 2) (B b V N x R v : PTm n)
    (hB : Γ ⊢[PRAAx] shape B b V) (hNV : Γ ⊢[PRAAx] le N V) (hR : Γ ⊢[PRAAx] le R N) :
    Γ ⊢[PRAAx] le (omega w B b V (monus N R) x)
      (extensionRowMass (ambientWeightB w) (coordinateTable B b N) b N (ambientData B V x) R v) := by
  let A := coordinateTable B b N
  let P := digitRows b R v
  let m := rejectedMask A P b R N
  have minimum := omega_le_omitted w B b V (monus N R) x m (rejected_mask_bound A P b R N)
    (rejected_ambient_eligible B P b V N R hB hNV hR)
  refine le_trans minimum (row_sum_le_extension_mass (omittedBody w) (ambientWeightB w)
    A b N (ambientData B V x) R v (pairT m x) ?_)
  ipra_enter [hi] using [A, P, m]
  exact le_congr ((omitted_body_at w _ _ (var 0)).eqTrans
    (congrMul (ambient_weight_at w _ _ _ _ _ _ (var 0)).eqSymm (rejected_mask_omission_at _ _ _ _ _ (var 0) hi))).eqSymm
    (.eqRefl _) (le_refl _)

/-- The bound program reads only the ambient rows, the weight data, and the remaining dimension. -/
def ambientCutB (w : PTm 2) : PTm 2 :=
  let d := sndT (sndT (var 1))
  let y := ambientPayload d
  omega w (fstT y) (fstT d) (fstT (sndT y)) (monus (fstT (sndT d)) (var 0)) (sndT (sndT y))

/-- Read the ambient cut without referring to the contents of the restricted table. -/
theorem ambient_cut_at (w : PTm 2) (A B b V N x R : PTm n) :
    Γ ⊢[PRAAx] inst2 (ambientCutB w) R (pairT b (pairT b (validityData A b N (ambientData B V x)))) ≐
      omega w B b V (monus N R) x := by
  let y := ambientData B V x
  let d := validityData A b N y
  let input := pairT b (pairT b d)
  let z := sndT (sndT input)
  have outer : Γ ⊢[PRAAx] sndT input ≐ pairT b d := snd_pair b _
  have data : Γ ⊢[PRAAx] z ≐ d := (congrSnd outer).eqTrans (snd_pair b d)
  have raw : Γ ⊢[PRAAx] ambientPayload z ≐ y := by
    refine Prf.eqTrans ?_ (ambient_payload_at A B b V N x)
    ipra_congr (ambientPayload (var 0) : PTm 1) with [data] using [subst_ambientPayload]
  have hN : Γ ⊢[PRAAx] fstT (sndT z) ≐ N :=
    (congrFst ((congrSnd data).eqTrans (snd_pair b (pairT N (pairT A y))))).eqTrans (fst_pair _ _)
  have tail := (congrSnd raw).eqTrans (snd_pair B (pairT V x))
  change Γ ⊢[PRAAx] Syn.subst ![R, input] (ambientCutB w) ≐ _
  simp only [ambientCutB, subst_ambientPayload, subst_omega, subst_sndT, subst_fstT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, PTm.subst_monus]
  ipra_congr (omega w (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
    with [(congrFst raw).eqTrans (fst_pair B _), (congrFst data).eqTrans (fst_pair b _),
      (congrFst tail).eqTrans (fst_pair V x), congrMonus hN (.eqRefl R),
      (congrSnd tail).eqTrans (snd_pair V x)] using [subst_omega]

/-- The product of the ambient cuts, with no selected row table as an input. -/
def ambientOmegaProduct (w : PTm 2) (B b V N x : PTm n) : PTm n :=
  ap2 (prodF (ambientCutB w)) N (pairT b (pairT b (validityData zero b N (ambientData B V x))))

theorem ambient_product_at (w : PTm 2) (A B b V N x : PTm n) :
    Γ ⊢[PRAAx] ambientOmegaProduct w B b V N x ≐
      ap2 (prodF (ambientCutB w)) N (pairT b (pairT b (validityData A b N (ambientData B V x)))) := by
  refine prod_congr_bounded (ambientCutB w) (ambientCutB w) _ _ N ?_
  ipra_enter [_hi] using [validityData]
  exact (ambient_cut_at w zero _ _ _ _ _ (var 0)).eqTrans (ambient_cut_at w _ _ _ _ _ _ (var 0)).eqSymm

/-- The ambient product bounds the weighted nonzero minors of the selected coordinates. -/
theorem ambient_product_le_coordinate_support (w : PTm 2) (B b V N x : PTm n)
    (hB : Γ ⊢[PRAAx] shape B b V) (hNV : Γ ⊢[PRAAx] le N V) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] le (ambientOmegaProduct w B b V N x)
      (factorial N * ap2 (sumF (minorSupportWeightB (ambientWeightB w))) (pw b N)
        (pairT (coordinateTable B b N)
          (selectionData b N (validityData (coordinateTable B b N) b N (ambientData B V x))))) := by
  let A := coordinateTable B b N
  let y := ambientData B V x
  have rowBounds : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N) ⟶
      rowMassLower (ambientWeightB w) (ambientCutB w) (Syn.shift A) (Syn.shift b) (Syn.shift N) (Syn.shift y) (var 0)) := by
    ipra_enter [hr] with [hB, hNV] using [A, y]
    unfold rowMassLower
    ipra_enter [_hv] with [hB, hNV, hr] using [validityData]
    exact le_congr (ambient_cut_at w _ _ _ _ _ _ (var 1)).eqSymm (.eqRefl _)
      (ambient_omega_le_extension_mass w _ _ _ _ _ (var 1) (var 0) hB hNV (le_of_lt hr))
  have support := path_extension_product_bound (ambientWeightB w) (ambientCutB w) A b N y hb
    (extension_bounds_of_row_mass_lower (ambientWeightB w) (ambientCutB w) A b N y hb rowBounds)
  exact le_congr (ambient_product_at w A B b V N x).eqSymm (.eqRefl _) support

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRowCoordinateSupport
