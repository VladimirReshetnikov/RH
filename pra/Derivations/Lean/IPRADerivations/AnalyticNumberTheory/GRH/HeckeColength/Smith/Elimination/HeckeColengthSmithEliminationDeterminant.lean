import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Smith.Elimination.HeckeColengthSmithEliminationCanonical
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Smith.Elimination.HeckeColengthSmithAccumulatedDet
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Smith.Elimination.HeckeColengthSmithPaidPivot

/-! Bounded induction preserves the actual determinant product over
every computed live Smith prefix. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSmithEliminationDeterminant

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open PacketLanguage (primeCode)
open HeckeColengthIrreducibleSearch (firstMonicIrreducibleWord subst_firstMonicIrreducibleWord)
open HeckeColengthMonicTensor (monicProductWord subst_monicProductWord)
open HeckeColengthMonicWordLift (prescribedMonicWord subst_prescribedMonicWord)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthPackedProducts (productTable subst_productTable)
open HeckeColengthPivotMatrix (unitVector)
open HeckeColengthSelectedDeterminant (residueWordVector)
open TerminalRowMultiplicity (subst_digitRows)
open HeckeColengthPackedMinor (unitWord)
open HeckeColengthResidueSums (scalarVector subst_scalarVector)
open HeckeColengthSmithPaidPivot (monic_paid_smith_pivot_strict)
open HeckeColengthRawPivotUnitReading (raw_packet_tensor_unit_fields)
open HeckeColengthResidueAlgebra (productVector subst_productVector)
open HeckeColengthResidueDeterminant (residueDeterminant subst_residueDeterminant)
open HeckeColengthResidueUnitDeterminant (rawPacketFromTensor subst_rawPacketFromTensor)
open HeckeColengthSmithCanonicalBit (smithCanonicalBit subst_smithCanonicalBit smith_canonical_bit_reflect)
open HeckeColengthSmithEliminationCanonical (state_canonical_at_width smith_elimination_canonical)
open HeckeColengthSmithEliminationWidth (smith_elimination_width_succ)
open HeckeColengthSmithElimination (smithAdvance smithElimination subst_smithElimination smithState
  smithStateField subst_smithStateField smith_state_field_at smith_elimination_zero smith_elimination_succ)
open HeckeColengthSmithMatrixMinimum (smithMatrixMinimum subst_smithMatrixMinimum)
open HeckeColengthSmithAccumulatedDet (monic_smith_advance_preserves_determinant)

set_option autoImplicit false
set_option maxHeartbeats 900000

variable {k : ℕ} {Γ : List (Fm PTm k)}

/-- The actual accumulated product times the determinant of the
actual current matrix, all in the same residue basis. -/
def smithStateDeterminant (P C U state : PTm k) : PTm k :=
  let Q := modulus P
  let T := productTable P C
  let d := width P
  productVector Q T d (smithStateField state 3)
    (residueDeterminant Q T d U (smithStateField state 0) (smithStateField state 1))

ipra_subst smithStateDeterminant [subst_productVector, subst_residueDeterminant, subst_smithStateField,
  subst_productTable, modulus, width, subst_fstT, subst_sndT]

private theorem state_determinant_congr (P C U : PTm k) {X Y : PTm k} (eq : Γ ⊢[PRAAx] X ≐ Y) :
    Γ ⊢[PRAAx] smithStateDeterminant P C U X ≐ smithStateDeterminant P C U Y := by
  ipra_congr (smithStateDeterminant (var 0) (var 1) (var 2) (var 3) : PTm 4)
    with [.eqRefl P, .eqRefl C, .eqRefl U, eq]

private def stateMinimum (P p H state : PTm k) : PTm k :=
  smithMatrixMinimum p H (width P) (smithStateField state 0) (smithStateField state 1)

ipra_subst stateMinimum [subst_smithMatrixMinimum, width, subst_fstT, subst_sndT, subst_smithStateField]

/-- At each earlier program state the computed minimum stays below
the exact packet precision. -/
def smithLivePrefix (P C p H A n U N : PTm k) : Fm PTm k :=
  .all (lt (var 0) (Syn.shift N) ⟶ lt
    (stateMinimum (Syn.shift P) (Syn.shift p) (Syn.shift H)
      (smithElimination (Syn.shift P) (Syn.shift C) (Syn.shift p) (Syn.shift H)
        (Syn.shift A) (Syn.shift n) (Syn.shift U) (var 0))) (Syn.shift H))

ipra_subst smithLivePrefix [subst_stateMinimum, subst_smithElimination, subst_lt, Syn.subst_shift, Syn.shift_subst]

private theorem smith_live_prefix_at (P C p H A n U N i : PTm k)
    (hlive : Γ ⊢[PRAAx] smithLivePrefix P C p H A n U N) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] lt (stateMinimum P p H (smithElimination P C p H A n U i)) H := by
  ipra_elim hlive at i with [hi] using [smithLivePrefix]

/-- A residue multiplier pays a determinant budget at the same packet
precision. The right side is the literal constant-basis unit. -/
def smithDeterminantPaid (P C p H det W : PTm k) : Fm PTm k :=
  let Q := modulus P
  let d := width P
  productVector Q (productTable P C) d det W ≐ scalarVector Q d (pw p H) (unitVector P)

ipra_subst smithDeterminantPaid [subst_productVector, subst_scalarVector, subst_productTable, unitVector, unitWord,
  modulus, width, residueWordVector, subst_digitRows, subst_fstT, subst_sndT, pw, subst_ap2]

private theorem paid_determinant_congr (P C p H W : PTm k) {A B : PTm k} (eq : Γ ⊢[PRAAx] A ≐ B)
    (paid : Γ ⊢[PRAAx] smithDeterminantPaid P C p H B W) :
    Γ ⊢[PRAAx] smithDeterminantPaid P C p H A W := by
  have product : Γ ⊢[PRAAx] productVector (modulus P) (productTable P C) (width P) A W ≐
      productVector (modulus P) (productTable P C) (width P) B W := by
    ipra_congr (productVector (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
      with [.eqRefl _, .eqRefl _, .eqRefl _, eq, .eqRefl _]
  exact product.eqTrans paid

private theorem monic_smith_elimination_determinant_core (p D S A n U H W N : PTm k)
    (hpc : Γ ⊢[PRAAx] le one (ap1 primeCode p)) (hD : Γ ⊢[PRAAx] le one D)
    (found : Γ ⊢[PRAAx] lt (firstMonicIrreducibleWord p D) (pw p D)) (hN : Γ ⊢[PRAAx] le N n) :
    let q := pw p (succ H)
    let C := monicProductWord q D (prescribedMonicWord p (succ H) D)
    let P := rawPacketFromTensor q D C S
    (Γ ⊢[PRAAx] smithCanonicalBit (modulus P) (width P) A n ≐ one) →
    (Γ ⊢[PRAAx] smithLivePrefix P C p (succ H) A n U N ⋎
      smithDeterminantPaid P C p H (smithStateDeterminant P C U (smithState A n zero U)) W) →
    (Γ ⊢[PRAAx] smithStateDeterminant P C U (smithElimination P C p (succ H) A n U N) ≐
      smithStateDeterminant P C U (smithState A n zero U)) := by
  intro q C P input canContinue
  let initial := smithStateDeterminant P C U (smithState A n zero U)
  change Γ ⊢[PRAAx] smithStateDeterminant P C U (smithElimination P C p (succ H) A n U N) ≐ initial
  ipra_qfind_upto N with
    (smithStateDeterminant (Syn.shift P) (Syn.shift C) (Syn.shift U)
      (smithElimination (Syn.shift P) (Syn.shift C) (Syn.shift p) (Syn.shift (succ H))
        (Syn.shift A) (Syn.shift n) (Syn.shift U) (var 0)) ≐ Syn.shift initial)
  · exact state_determinant_congr P C U (smith_elimination_zero P C p (succ H) A n U)
  · ipra_step [hI, ltT] with [hN, hpc, hD, found, input, canContinue] using [q, C, P, initial]
    let p' := Syn.subst (var ∘ Fin.succ) p; let D' := Syn.subst (var ∘ Fin.succ) D
    let S' := Syn.subst (var ∘ Fin.succ) S; let A' := Syn.subst (var ∘ Fin.succ) A
    let n' := Syn.subst (var ∘ Fin.succ) n; let U' := Syn.subst (var ∘ Fin.succ) U
    let H' := Syn.subst (var ∘ Fin.succ) H; let W' := Syn.subst (var ∘ Fin.succ) W
    let cap := succ H'; let q' := pw p' cap
    let C' := monicProductWord q' D' (prescribedMonicWord p' cap D')
    let P' := rawPacketFromTensor q' D' C' S'
    let state := smithElimination P' C' p' cap A' n' U' (var 0)
    let Aq := smithStateField state 0; let m := pred (smithStateField state 1)
    let e := smithStateField state 2; let V := smithStateField state 3
    let Q := modulus P'; let d := width P'; let T := productTable P' C'
    have ltN := lt_of_lt_of_le ltT hN
    have expand := smith_elimination_width_succ P' C' p' cap A' n' U' (var 0) ltN
    have dPos := le_congr (.eqRefl one) (raw_packet_tensor_unit_fields q' D' C' S').andE₂.andE₁.eqSymm hD
    have canon := smith_elimination_canonical P' C' p' cap A' n' U' (var 0)
      (le_trans le_one_two (prime_of_test hpc).andE₁) dPos (raw_packet_tensor_unit_fields q' D' C' S').andE₁ (le_of_lt ltN) input
    have mkExMin {Δ} (ex : Δ ⊢[PRAAx] smithStateField state 1 ≐ succ m) :
        Δ ⊢[PRAAx] stateMinimum P' p' cap state ≐ smithMatrixMinimum p' cap d Aq (succ m) := by
      unfold stateMinimum
      ipra_congr (smithMatrixMinimum (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
        with [.eqRefl p', .eqRefl cap, .eqRefl d, .eqRefl Aq, ex]
    have exMin := mkExMin expand
    have reduced := (smith_canonical_bit_reflect Q d Aq (succ m)).iffMp
      (state_canonical_at_width P' state (succ m) expand canon)
    have mkOldWidth {Δ} (ex : Δ ⊢[PRAAx] smithStateField state 1 ≐ succ m) :
        Δ ⊢[PRAAx] smithStateDeterminant P' C' U' state ≐
          productVector Q T d V (residueDeterminant Q T d U' Aq (succ m)) := by
      unfold smithStateDeterminant
      ipra_congr (productVector (var 0) (var 1) (var 2) (var 3)
        (residueDeterminant (var 0) (var 1) (var 2) (var 4) (var 5) (var 6)) : PTm 7)
        with [.eqRefl Q, .eqRefl T, .eqRefl d, .eqRefl V, .eqRefl U', .eqRefl Aq, ex]
    have oldWidth := mkOldWidth expand
    have strict := canContinue.orE
      (lt_congr exMin.wk (.eqRefl cap)
        (smith_live_prefix_at P' C' p' cap A' n' U' (Syn.subst (var ∘ Fin.succ) N) (var 0) Prf.hyp0 ltT.wk))
      (monic_paid_smith_pivot_strict p' D' S' H' Aq (succ m) U' V W' hpc.wk hD.wk
        (Order.succ_le_succ (zero_le m)) reduced.wk
        (paid_determinant_congr P' C' p' H' W' (oldWidth.eqSymm.eqTrans hI).wk Prf.hyp0))
    have advance := monic_smith_advance_preserves_determinant p' D' S' U' Aq m H' e V
      hpc hD found strict reduced
    exact (state_determinant_congr P' C' U' (smith_elimination_succ P' C' p' cap A' n' U' (var 0))).eqTrans
      (advance.eqSymm.eqTrans (oldWidth.eqSymm.eqTrans hI))

/-- The actual bounded recurrence preserves the original packed
determinant product over its live prefix. -/
theorem monic_smith_elimination_determinant (p D S A n U H N : PTm k)
    (hpc : Γ ⊢[PRAAx] le one (ap1 primeCode p)) (hD : Γ ⊢[PRAAx] le one D)
    (found : Γ ⊢[PRAAx] lt (firstMonicIrreducibleWord p D) (pw p D)) (hN : Γ ⊢[PRAAx] le N n) :
    let q := pw p (succ H)
    let C := monicProductWord q D (prescribedMonicWord p (succ H) D)
    let P := rawPacketFromTensor q D C S
    (Γ ⊢[PRAAx] smithCanonicalBit (modulus P) (width P) A n ≐ one) →
    (Γ ⊢[PRAAx] smithLivePrefix P C p (succ H) A n U N) →
    (Γ ⊢[PRAAx] smithStateDeterminant P C U (smithElimination P C p (succ H) A n U N) ≐
      smithStateDeterminant P C U (smithState A n zero U)) := by
  intro q C P input livePrefix
  exact monic_smith_elimination_determinant_core p D S A n U H zero N hpc hD found hN input (.orI₁ livePrefix)

/-- The original paid determinant budget supplies every strict pivot
needed by the actual bounded elimination. -/
theorem monic_smith_paid_elimination_determinant (p D S A n U H W N : PTm k)
    (hpc : Γ ⊢[PRAAx] le one (ap1 primeCode p)) (hD : Γ ⊢[PRAAx] le one D)
    (found : Γ ⊢[PRAAx] lt (firstMonicIrreducibleWord p D) (pw p D)) (hN : Γ ⊢[PRAAx] le N n) :
    let q := pw p (succ H)
    let C := monicProductWord q D (prescribedMonicWord p (succ H) D)
    let P := rawPacketFromTensor q D C S
    (Γ ⊢[PRAAx] smithCanonicalBit (modulus P) (width P) A n ≐ one) →
    (Γ ⊢[PRAAx] smithDeterminantPaid P C p H (smithStateDeterminant P C U (smithState A n zero U)) W) →
    (Γ ⊢[PRAAx] smithStateDeterminant P C U (smithElimination P C p (succ H) A n U N) ≐
      smithStateDeterminant P C U (smithState A n zero U)) := by
  intro q C P input paid
  exact monic_smith_elimination_determinant_core p D S A n U H W N hpc hD found hN input (.orI₂ paid)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSmithEliminationDeterminant
