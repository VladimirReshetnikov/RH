import IPRADerivations.Analysis.Polynomials.CompanionMatrices.GaussianMonicAnnihilatingMatrix

/-!
# Cyclic coordinates for arbitrary multiplication stages

Each original multiplication stage is a weighted sum of shifted
constant-vector stages. The weights are the original specialized
coefficient entries, in descending coefficient order.
-/

namespace LeanProofs.IPRA.Analysis.GaussianMonicOrbitCoordinates

open_ipra
open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm formula)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalMatrixFiniteSums
  (scalarDot scalarBody subst_scalarData scalar_body_at deltaSum delta_body_at sum_delta)
open GaussianRationalFiniteSum (sum_congr_bounded)
open GaussianTranslatedNonconstant (recode recode_eq)
open GaussianPolynomialMonicCompanion
  (rowShape subst_rowShape values subst_values values_lookup monicValues)
open GaussianPolynomialMultiplicationMatrix (stage subst_stage stage_zero normalized_values_entry slot
  slot_range)
open GaussianMonicCompanionAction (column column_lookup scalarCompanion multiplication_stage_succ)
open GaussianMonicCyclicBasis (orbit orbit_basis basis_slot)
open GaussianMonicShiftedOrbit
  (weighted subst_weighted weighted_cell weighted_term_at weighted_succ subst_column)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def weightBody : PTm 2 := entry (var 1) (var 0)

private theorem weight_body_at (k W : PTm n) : inst2 weightBody k W = entry W k := by
  simp only [weightBody,inst2,subst_entry,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]

private theorem weighted_identity (F m c x W r : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hF : Γ ⊢[PRAAx] rowShape F m c) (hr : Γ ⊢[PRAAx] lt r m) :
    Γ ⊢[PRAAx] cell (weighted F m c x m zero W) r zero ≐ recode (entry W r) := by
  refine (weighted_cell F m c x m zero W r hr).eqTrans ?_
  have h : Γ ⊢[PRAAx] scalarDot (GaussianMonicShiftedOrbit.orbitTable F m c x m zero)
      (column W m) m r zero ≐ deltaSum weightBody m r W := by
    unfold scalarDot deltaSum
    refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
    ipra_enter [kk] with [mm := hm, ff := hF, rr := hr] using [subst_rowShape]
    refine (weighted_term_at _ _ _ _ _ zero _ _ (var 0) rr kk).eqTrans
      ((qmul_congr ((entry_congr ?_ (.eqRefl _)).eqTrans
        ((orbit_basis _ _ _ (Syn.shift x) (slot _ (var 0)) _ mm ff (slot_range _ (var 0) kk) rr).eqTrans
          (basis_slot _ (var 0) _ kk))) (.eqRefl _)).eqTrans ?_)
    · dsimp only [Syn.shift]
      ipra_congr (orbit (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
        with [.eqRefl _, .eqRefl _, .eqRefl _, .eqRefl _, zero_add _]
    · have delta := delta_body_at (Γ := lt (var 0) (Syn.shift m) :: Γ.map Fm.shift)
        weightBody (Syn.shift r) (var 0) (Syn.shift W)
      rw [weight_body_at] at delta
      exact delta.eqSymm
  exact h.eqTrans (by simpa only [weight_body_at] using GaussianRationalMatrixFiniteSums.sum_delta weightBody m r W hr)

/-- Two descriptions of the same stage agree in every bounded coefficient slot. -/
def stageCoordinates (F G m a c x N W j : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift m) ⟶
    entry (values (stage (Syn.shift F) (Syn.shift G) (Syn.shift m) (Syn.shift a) (Syn.shift c)
        (Syn.shift j)) (Syn.shift m) (Syn.shift x)) (var 0) ≐
      cell (weighted (Syn.shift F) (Syn.shift m) (Syn.shift c) (Syn.shift x) (Syn.shift N)
        (Syn.shift j) (Syn.shift W)) (var 0) zero)

ipra_subst stageCoordinates [Syn.subst_shift,Syn.shift_subst,subst_entry,subst_values,subst_stage,
  subst_cell,subst_weighted,ConciseIPRA.PTm.subst_zero]

/-- The literal stage agrees with an orbit that began at a supplied shift. -/
def shiftedStageCoordinates (F G m a c x N W u j : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift m) ⟶
    entry (values (stage (Syn.shift F) (Syn.shift G) (Syn.shift m) (Syn.shift a) (Syn.shift c)
        (Syn.shift j)) (Syn.shift m) (Syn.shift x)) (var 0) ≐
      cell (weighted (Syn.shift F) (Syn.shift m) (Syn.shift c) (Syn.shift x) (Syn.shift N)
        (Syn.shift u+Syn.shift j) (Syn.shift W)) (var 0) zero)

ipra_subst shiftedStageCoordinates [Syn.subst_shift,Syn.shift_subst,subst_entry,subst_values,subst_stage,
  subst_cell,subst_weighted,PTm.subst_add,ConciseIPRA.PTm.subst_zero]

private def coordinatesSyntax (F G m a c x N W u j : PTm n) : BFm n :=
  .all m (.eq
    (entry (values (stage (Syn.shift F) (Syn.shift G) (Syn.shift m) (Syn.shift a) (Syn.shift c)
        (Syn.shift j)) (Syn.shift m) (Syn.shift x)) (var 0))
    (cell (weighted (Syn.shift F) (Syn.shift m) (Syn.shift c) (Syn.shift x) (Syn.shift N)
        (Syn.shift u+Syn.shift j) (Syn.shift W)) (var 0) zero))

private theorem coordinates_formula (F G m a c x N W u j : PTm n) :
    formula (coordinatesSyntax F G m a c x N W u j) = shiftedStageCoordinates F G m a c x N W u j := rfl

private theorem coordinates_at (F G m a c x N W j r : PTm n)
    (h : Γ ⊢[PRAAx] stageCoordinates F G m a c x N W j) (hr : Γ ⊢[PRAAx] lt r m) : Γ ⊢[PRAAx]
    entry (values (stage F G m a c j) m x) r ≐ cell (weighted F m c x N j W) r zero := by
  ipra_elim h at r with [hr] using [stageCoordinates]

private theorem coordinates_zero (F G m a c x r : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hF : Γ ⊢[PRAAx] rowShape F m c) (hr : Γ ⊢[PRAAx] lt r m) : Γ ⊢[PRAAx]
    entry (values (stage F G m a c zero) m x) r ≐
      cell (weighted F m c x m zero (values G m x)) r zero := by
  have e := GaussianPolynomialMonicCompanion.values_congr (stage_zero (Γ := Γ) F G m a c)
    (.eqRefl m) (.eqRefl x)
  have can : Γ ⊢[PRAAx] GaussianRationalHorner.canonical (entry (values G m x) r) :=
    GaussianRationalHorner.canonical_congr (values_lookup G m x r hr)
      (GaussianRationalHorner.horner_canonical _ _ _)
  exact (entry_congr e (.eqRefl _)).eqTrans
    ((normalized_values_entry G m r x hr).eqTrans
      ((recode_eq _ can).eqSymm.eqTrans (weighted_identity F m c x (values G m x) r hm hF hr).eqSymm))

private theorem weighted_index (F m c x N W r : PTm n) {i j : PTm n} (h : Γ ⊢[PRAAx] i ≐ j) :
    Γ ⊢[PRAAx] cell (weighted F m c x N i W) r zero ≐ cell (weighted F m c x N j W) r zero := by
  ipra_congr (cell (weighted (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6)) (var 7) zero : PTm 8)
    with [.eqRefl F,.eqRefl m,.eqRefl c,.eqRefl x,.eqRefl N,h,.eqRefl W,.eqRefl r]

private theorem shifted_coordinates_at (F G m a c x N W u j r : PTm n)
    (h : Γ ⊢[PRAAx] shiftedStageCoordinates F G m a c x N W u j) (hr : Γ ⊢[PRAAx] lt r m) : Γ ⊢[PRAAx]
    entry (values (stage F G m a c j) m x) r ≐ cell (weighted F m c x N (u+j) W) r zero := by
  ipra_elim h at r with [hr] using [shiftedStageCoordinates]

private theorem coordinates_step (F G m a c x N W u j r : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hF : Γ ⊢[PRAAx] rowShape F m c)
    (hG : Γ ⊢[PRAAx] rowShape G m a) (hr : Γ ⊢[PRAAx] lt r m)
    (h : Γ ⊢[PRAAx] shiftedStageCoordinates F G m a c x N W u j) : Γ ⊢[PRAAx]
    entry (values (stage F G m a c (succ j)) m x) r ≐
      cell (weighted F m c x N (u+succ j) W) r zero := by
  let T := scalarCompanion (monicValues F m x) m
  let V := column (values (stage F G m a c j) m x) m
  let Y := weighted F m c x N (u+j) W
  have dot : Γ ⊢[PRAAx] scalarDot T V m r zero ≐ scalarDot T Y m r zero := by
    unfold scalarDot
    refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
    ipra_enter [hin] with [hs := h] using [V, Y, subst_shiftedStageCoordinates]
    exact (scalar_body_at (Syn.shift T) _ (Syn.shift r) zero (var 0)).eqTrans
      ((qmul_congr (.eqRefl _) ((column_lookup _ _ (var 0) hin).eqTrans
        (shifted_coordinates_at _ _ _ _ _ _ _ _ _ _ (var 0) hs hin))).eqTrans
        (scalar_body_at (Syn.shift T) _ (Syn.shift r) zero (var 0)).eqSymm)
  exact (multiplication_stage_succ F G m a c j x r hm hF hG hr).eqTrans
    (dot.eqTrans ((weighted_succ F m c x N (u+j) W r hm hF hr).eqSymm.eqTrans
      (weighted_index F m c x N W r (add_succ _ _).eqSymm)))

/-- An initial orbit description transports to every literal stage. -/
theorem literal_stage_from_shifted_coordinates (F G m a c x N W u j r : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hF : Γ ⊢[PRAAx] rowShape F m c)
    (hG : Γ ⊢[PRAAx] rowShape G m a) (hStart : Γ ⊢[PRAAx] shiftedStageCoordinates F G m a c x N W u zero)
    (hr : Γ ⊢[PRAAx] lt r m) : Γ ⊢[PRAAx]
    entry (values (stage F G m a c j) m x) r ≐
      cell (weighted F m c x N (u+j) W) r zero := by
  let A := coordinatesSyntax (Syn.shift F) (Syn.shift G) (Syn.shift m) (Syn.shift a) (Syn.shift c) (Syn.shift x) (Syn.shift N) (Syn.shift W) (Syn.shift u) (var 0)
  have all : Γ ⊢[PRAAx] .all (shiftedStageCoordinates (Syn.shift F) (Syn.shift G) (Syn.shift m) (Syn.shift a) (Syn.shift c) (Syn.shift x) (Syn.shift N) (Syn.shift W) (Syn.shift u) (var 0)) := by
    rw [← coordinates_formula]
    refine LeanProofs.IPRA.Foundations.BoundedSyntaxInduction.induction A ?_ ?_
    · simp only [A,coordinates_formula,subst_shiftedStageCoordinates,Syn.subst_inst_shift,Syn.subst_var,Syn.inst_zero]
      exact hStart
    · simp only [A,coordinates_formula,subst_shiftedStageCoordinates,subst_repl_shift,Syn.subst_var,Syn.repl_zero]
      let Δ := shiftedStageCoordinates (Syn.shift F) (Syn.shift G) (Syn.shift m) (Syn.shift a) (Syn.shift c)
        (Syn.shift x) (Syn.shift N) (Syn.shift W) (Syn.shift u) (var 0) :: Γ.map Fm.shift
      have hm' : Δ ⊢[PRAAx] le one (Syn.shift m) := by simpa [Δ, Fm.shift, Syn.shift] using hm.shift.wk
      have hF' : Δ ⊢[PRAAx] rowShape (Syn.shift F) (Syn.shift m) (Syn.shift c) := by
        simpa [Δ, Fm.shift, Syn.shift] using hF.shift.wk
      have hG' : Δ ⊢[PRAAx] rowShape (Syn.shift G) (Syn.shift m) (Syn.shift a) := by
        simpa [Δ, Fm.shift, Syn.shift] using hG.shift.wk
      have ih0 : Δ ⊢[PRAAx] shiftedStageCoordinates (Syn.shift F) (Syn.shift G) (Syn.shift m)
          (Syn.shift a) (Syn.shift c) (Syn.shift x) (Syn.shift N) (Syn.shift W) (Syn.shift u) (var 0) := Prf.hyp0
      ipra_enter [hin] with [ih := ih0, mm := hm', ff := hF', gg := hG'] using
        [Δ, subst_shiftedStageCoordinates, subst_rowShape]
      exact coordinates_step _ _ _ _ _ _ _ _ _ (var 1) (var 0) mm ff gg hin ih
  have h : Γ ⊢[PRAAx] shiftedStageCoordinates F G m a c x N W u j := by
    simpa only [subst_shiftedStageCoordinates,Syn.subst_inst_shift,Syn.subst_var,Syn.inst_zero] using all.allE j
  exact shifted_coordinates_at F G m a c x N W u j r h hr

/-- Unshifted initial coordinates transport to every literal stage. -/
theorem literal_stage_from_coordinates (F G m a c x N W j r : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hF : Γ ⊢[PRAAx] rowShape F m c)
    (hG : Γ ⊢[PRAAx] rowShape G m a) (hStart : Γ ⊢[PRAAx] stageCoordinates F G m a c x N W zero)
    (hr : Γ ⊢[PRAAx] lt r m) : Γ ⊢[PRAAx]
    entry (values (stage F G m a c j) m x) r ≐ cell (weighted F m c x N j W) r zero := by
  have initial : Γ ⊢[PRAAx] shiftedStageCoordinates F G m a c x N W zero zero := by
    ipra_enter [hin] with [init := hStart] using [subst_stageCoordinates]
    exact (coordinates_at _ _ _ _ _ _ _ _ zero (var 0) init hin).eqTrans
      (weighted_index _ _ _ _ _ _ (var 0) (zero_add zero).eqSymm)
  exact (literal_stage_from_shifted_coordinates F G m a c x N W zero j r hm hF hG initial hr).eqTrans
    (weighted_index F m c x N W r (zero_add _))

theorem literal_stage_coordinates (F G m a c x j r : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hF : Γ ⊢[PRAAx] rowShape F m c)
    (hG : Γ ⊢[PRAAx] rowShape G m a) (hr : Γ ⊢[PRAAx] lt r m) : Γ ⊢[PRAAx]
    entry (values (stage F G m a c j) m x) r ≐
      cell (weighted F m c x m j (values G m x)) r zero := by
  refine literal_stage_from_coordinates F G m a c x m (values G m x) j r hm hF hG ?_ hr
  ipra_enter [hin] with [mm := hm, ff := hF] using [subst_rowShape]
  exact coordinates_zero _ _ _ _ _ _ (var 0) mm ff hin

open GaussianPolynomialMultiplicationMatrix (bound subst_bound stage_shape)

/-- Restarting the weighted orbit from a literal stage simply adds its
original shift to every subsequent exponent. -/
theorem weighted_restart (F G m a c x u j r : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hF : Γ ⊢[PRAAx] rowShape F m c)
    (hG : Γ ⊢[PRAAx] rowShape G m a) (hr : Γ ⊢[PRAAx] lt r m) : Γ ⊢[PRAAx]
    cell (weighted F m c x m j (values (stage F G m a c u) m x)) r zero ≐
      cell (weighted F m c x m (u+j) (values G m x)) r zero := by
  let R := stage F G m a c u
  let d := bound a c u
  have initial : Γ ⊢[PRAAx] shiftedStageCoordinates F R m d c x m (values G m x) u zero := by
    ipra_enter [hin] with [mm := hm, ff := hF, gg := hG] using [R, d, subst_rowShape]
    exact (entry_congr (GaussianPolynomialMonicCompanion.values_congr
        (stage_zero _ _ _ _ _) (.eqRefl _) (.eqRefl _)) (.eqRefl (var 0))).eqTrans
      ((normalized_values_entry _ _ (var 0) _ hin).eqTrans
        ((literal_stage_coordinates _ _ _ _ _ _ _ (var 0) mm ff gg hin).eqTrans
          (weighted_index _ _ _ _ _ _ (var 0) (add_zero _).eqSymm)))
  have shape := stage_shape (Γ := Γ) F G m a c u hG
  exact (literal_stage_coordinates F R m d c x j r hm hF shape hr).eqSymm.eqTrans
    (literal_stage_from_shifted_coordinates F R m d c x m (values G m x) u j r hm hF shape initial hr)

theorem actual_literal_stage_coordinates_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 8
    (le one (var 2) ⟶ rowShape (var 0) (var 2) (var 4) ⟶ rowShape (var 1) (var 2) (var 3) ⟶
      lt (var 7) (var 2) ⟶
      entry (values (stage (var 0) (var 1) (var 2) (var 3) (var 4) (var 6)) (var 2) (var 5)) (var 7) ≐
        cell (weighted (var 0) (var 2) (var 4) (var 5) (var 2) (var 6) (values (var 1) (var 2) (var 5)))
          (var 7) zero) :=
  closeUniv 8 (.impI (.impI (.impI (.impI
    (literal_stage_coordinates _ _ _ _ _ _ _ _ Prf.hyp1.wk.wk hyp2 Prf.hyp1 Prf.hyp0)))))

end LeanProofs.IPRA.Analysis.GaussianMonicOrbitCoordinates
