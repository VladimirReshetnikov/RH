import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Smith.Elimination.HeckeColengthSmithExponentStep
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Smith.Elimination.HeckeColengthSmithExponentWord

/-! The actual computed Smith exponent sum is bounded by the original
paid determinant at every bounded stage. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSmithEliminationExponent

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open PacketLanguage (primeCode)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open HeckeColengthIrreducibleSearch (firstMonicIrreducibleWord subst_firstMonicIrreducibleWord)
open HeckeColengthMonicTensor (monicProductWord subst_monicProductWord)
open HeckeColengthMonicWordLift (prescribedMonicWord subst_prescribedMonicWord)
open HeckeColengthNormalizedColumn (divisibleResidueRow subst_divisibleResidueRow)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthPackedProducts (productTable)
open HeckeColengthPivotMatrix (unitVector)
open HeckeColengthRawPivotUnitReading (raw_packet_tensor_unit_fields)
open HeckeColengthResidueAlgebra (productVector)
open HeckeColengthResidueDeterminant (residueDeterminant)
open HeckeColengthResidueUnitDeterminant (rawPacketFromTensor subst_rawPacketFromTensor)
open HeckeColengthSelectedDeterminant (residueWordVector residue_word_vector_at)
open HeckeColengthSmithCanonicalBit (smithCanonicalBit subst_smithCanonicalBit smith_canonical_bit_reflect
  residueFactorBit subst_residueFactorBit residue_factor_bit_reflect)
open HeckeColengthSmithElimination (smithElimination subst_smithElimination smithState subst_smithState
  smithStateField subst_smithStateField smith_state_field_at smith_state_field_congr smith_elimination_zero
  smith_elimination_succ)
open HeckeColengthSmithEliminationCanonical (state_canonical_at_width smith_elimination_canonical)
open HeckeColengthSmithEliminationDeterminant (smithStateDeterminant subst_smithStateDeterminant
  smithDeterminantPaid subst_smithDeterminantPaid monic_smith_paid_elimination_determinant)
open HeckeColengthSmithEliminationWidth (smith_elimination_width_succ)
open HeckeColengthSmithExponentStep (monic_smith_paid_advance_exponent)
open HeckeColengthSmithExponentWord (smithExponentPrefixSum smith_emitted_sum_eq_register)
open TerminalRowMultiplicity (subst_digitRows)

set_option autoImplicit false
set_option maxHeartbeats 950000

variable {k : ℕ} {Γ : List (Fm PTm k)}

private def stateExponentBound (P p H state : PTm k) : Fm PTm k :=
  let e := smithStateField state 2
  let V := smithStateField state 3
  le e H ⋏ residueFactorBit (modulus P) (width P) (pw p e) V ≐ one

ipra_subst stateExponentBound [subst_le, subst_smithStateField, subst_residueFactorBit,
  modulus, width, subst_fstT, subst_sndT, pw, subst_ap2]

private theorem state_exponent_bound_congr (P p H : PTm k) {X Y : PTm k}
    (eq : Γ ⊢[PRAAx] X ≐ Y) (h : Γ ⊢[PRAAx] stateExponentBound P p H Y) :
    Γ ⊢[PRAAx] stateExponentBound P p H X := by
  let Q := modulus P
  let d := width P
  have e := smith_state_field_congr 2 eq
  have V := smith_state_field_congr 3 eq
  have test : Γ ⊢[PRAAx] residueFactorBit Q d (pw p (smithStateField X 2)) (smithStateField X 3) ≐
      residueFactorBit Q d (pw p (smithStateField Y 2)) (smithStateField Y 3) := by
    ipra_congr (residueFactorBit (var 0) (var 1) (pw (var 2) (var 3)) (var 4) : PTm 5)
      with [.eqRefl Q, .eqRefl d, .eqRefl p, e, V]
  exact .andI (le_congr e.eqSymm (.eqRefl H) h.andE₁) (test.eqTrans h.andE₂)

private theorem initial_exponent_bound (P p H A n U : PTm k)
    (reduced : Γ ⊢[PRAAx] divisibleResidueRow (modulus P) (width P) one U) :
    Γ ⊢[PRAAx] stateExponentBound P p H (smithState A n zero U) := by
  let Q := modulus P
  let d := width P
  let init := smithState A n zero U
  have eEq : Γ ⊢[PRAAx] smithStateField init 2 ≐ zero := smith_state_field_at A n zero U 2
  have vEq : Γ ⊢[PRAAx] smithStateField init 3 ≐ U := smith_state_field_at A n zero U 3
  have powerEq := (congrAp2 powF eEq (.eqRefl p)).eqTrans (pw_zero p)
  have test : Γ ⊢[PRAAx] residueFactorBit Q d (pw p (smithStateField init 2)) (smithStateField init 3) ≐
      residueFactorBit Q d one U := by
    ipra_congr (residueFactorBit (var 0) (var 1) (var 2) (var 3) : PTm 4)
      with [.eqRefl Q, .eqRefl d, powerEq, vEq]
  exact .andI (le_congr eEq.eqSymm (.eqRefl H) (zero_le H))
    (test.eqTrans ((residue_factor_bit_reflect Q d one U).iffMpr reduced))

private theorem unit_vector_canonical (P : PTm k) (positive : Γ ⊢[PRAAx] le one (modulus P)) :
    Γ ⊢[PRAAx] divisibleResidueRow (modulus P) (width P) one (unitVector P) := by
  have pQ := positive.shift
  refine .allI (.impI ?_)
  simp [Fm.shift, Syn.shift] at pQ ⊢
  exact .andI (lt_congr (residue_word_vector_at _ _ _ (var 0) Prf.hyp0).eqSymm (.eqRefl _) (rem_lt _ _ pQ.wk)) (rem_one _)

/-- The exact bounded program's exponent register is at most the
original paid budget, and its pivot product has that exact common factor. -/
theorem monic_smith_paid_elimination_exponent (p D S A n H W N : PTm k)
    (hpc : Γ ⊢[PRAAx] le one (ap1 primeCode p)) (hD : Γ ⊢[PRAAx] le one D)
    (found : Γ ⊢[PRAAx] lt (firstMonicIrreducibleWord p D) (pw p D)) (hN : Γ ⊢[PRAAx] le N n) :
    let q := pw p (succ H)
    let C := monicProductWord q D (prescribedMonicWord p (succ H) D)
    let P := rawPacketFromTensor q D C S
    let Q := modulus P
    let d := width P
    let U := unitVector P
    let state := smithElimination P C p (succ H) A n U N
    let e := smithStateField state 2
    (Γ ⊢[PRAAx] smithCanonicalBit Q d A n ≐ one) →
    (Γ ⊢[PRAAx] smithDeterminantPaid P C p H (smithStateDeterminant P C U (smithState A n zero U)) W) →
    (Γ ⊢[PRAAx] le e H ⋏ divisibleResidueRow Q d (pw p e) (smithStateField state 3)) := by
  intro q C P Q d U state e input paid
  let I : Fm PTm (k+1) := stateExponentBound (Syn.shift P) (Syn.shift p) (Syn.shift H)
    (smithElimination (Syn.shift P) (Syn.shift C) (Syn.shift p) (Syn.shift (succ H))
      (Syn.shift A) (Syn.shift n) (Syn.shift U) (var 0))
  have hN' := hN.shift; have hpc' := hpc.shift; have hD' := hD.shift
  have found' := found.shift; have input' := input.shift; have paid' := paid.shift
  have result : Γ ⊢[PRAAx] I.subst (Syn.inst N) := by
    refine qfIndUpTo N (by exact ⟨trivial, trivial⟩) ?_ ?_
    · have fields := raw_packet_tensor_unit_fields (Γ := Γ) q D C S
      have hp := le_trans le_one_two (prime_of_test hpc).andE₁
      have positive := le_congr (.eqRefl one) fields.andE₁.eqSymm (pw_one_le hp (succ H))
      ipra_simpa_inst [I, subst_stateExponentBound, subst_smithElimination] using
        state_exponent_bound_congr P p H (smith_elimination_zero (Γ := Γ) P C p (succ H) A n U)
          (initial_exponent_bound P p H A n U (unit_vector_canonical P positive))
    · refine .impI ?_
      let Δ0 := lt (var 0) (Syn.shift N) :: I :: Γ.map Fm.shift
      have ltN0 : Δ0 ⊢[PRAAx] lt (var 0) (Syn.shift N) := Prf.hyp0
      have hI : Δ0 ⊢[PRAAx] I := Prf.hyp0.wk
      simp only [I, subst_stateExponentBound, subst_smithElimination,
        Syn.subst_var, Syn.repl_zero, subst_repl_shift]
      simp [Δ0, I, Fm.shift, Syn.shift, P, C, q, Q, d, U] at hN' hpc' hD' found' input' paid' ltN0 hI ⊢
      let p' := Syn.subst (var ∘ Fin.succ) p; let D' := Syn.subst (var ∘ Fin.succ) D
      let S' := Syn.subst (var ∘ Fin.succ) S; let A' := Syn.subst (var ∘ Fin.succ) A
      let n' := Syn.subst (var ∘ Fin.succ) n; let H' := Syn.subst (var ∘ Fin.succ) H
      let W' := Syn.subst (var ∘ Fin.succ) W
      let q' := pw p' (succ H')
      let C' := monicProductWord q' D' (prescribedMonicWord p' (succ H') D')
      let P' := rawPacketFromTensor q' D' C' S'
      let U' := unitVector P'
      let run := smithElimination P' C' p' (succ H') A' n' U' (var 0)
      let Δ := lt (var 0) (Syn.subst (var ∘ Fin.succ) N) :: stateExponentBound P' p' H' run ::
        List.map Fm.shift Γ
      let Aq := smithStateField run 0; let m := pred (smithStateField run 1)
      let c := smithStateField run 2; let V := smithStateField run 3
      let Q' := modulus P'; let d' := width P'; let T' := productTable P' C'
      have ltN := lt_of_lt_of_le ltN0 hN'.wk.wk
      have expand : Δ ⊢[PRAAx] smithStateField run 1 ≐ succ m :=
        smith_elimination_width_succ P' C' p' (succ H') A' n' U' (var 0) ltN
      have prime' : Δ ⊢[PRAAx] le one (ap1 primeCode p') := hpc'.wk.wk
      have Dpos : Δ ⊢[PRAAx] le one D' := hD'.wk.wk
      have primePos := le_trans le_one_two (prime_of_test prime').andE₁
      have fields := raw_packet_tensor_unit_fields (Γ := Δ) q' D' C' S'
      have dPos : Δ ⊢[PRAAx] le one d' := le_congr (.eqRefl one) fields.andE₂.andE₁.eqSymm Dpos
      have canonical := smith_elimination_canonical P' C' p' (succ H') A' n' U' (var 0)
        primePos dPos fields.andE₁ (le_of_lt ltN) input'.wk.wk
      have reduced := (smith_canonical_bit_reflect Q' d' Aq (succ m)).iffMp
        (state_canonical_at_width P' run (succ m) expand canonical)
      have earlier := (residue_factor_bit_reflect Q' d' (pw p' c) V).iffMp hI.andE₂
      have invariant := monic_smith_paid_elimination_determinant p' D' S' A' n' U' H' W' (var 0)
        prime' Dpos found'.wk.wk (le_of_lt ltN) input'.wk.wk paid'.wk.wk
      let current := productVector Q' T' d' V (residueDeterminant Q' T' d' U' Aq (succ m))
      have oldToCurrent : Δ ⊢[PRAAx] smithStateDeterminant P' C' U' run ≐ current := by
        unfold smithStateDeterminant current
        ipra_congr (productVector (var 0) (var 1) (var 2) (var 3)
          (residueDeterminant (var 0) (var 1) (var 2) (var 4) (var 5) (var 6)) : PTm 7)
          with [.eqRefl Q', .eqRefl T', .eqRefl d', .eqRefl V, .eqRefl U', .eqRefl Aq, expand]
      have payCurrent : Δ ⊢[PRAAx] smithDeterminantPaid P' C' p' H' current W' := by
        have payCongr : Δ ⊢[PRAAx] productVector Q' T' d' current W' ≐
            productVector Q' T' d' (smithStateDeterminant P' C' U' (smithState A' n' zero U')) W' := by
          ipra_congr (productVector (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
            with [.eqRefl Q', .eqRefl T', .eqRefl d', oldToCurrent.eqSymm.eqTrans invariant, .eqRefl W']
        exact payCongr.eqTrans paid'.wk.wk
      have step := monic_smith_paid_advance_exponent p' D' S' U' Aq m H' c V W'
        prime' Dpos found'.wk.wk reduced earlier payCurrent
      let next := HeckeColengthSmithElimination.smithAdvance P' C' p' (succ H') Aq m c V
      exact state_exponent_bound_congr P' p' H' (smith_elimination_succ (Γ := Δ) P' C' p' (succ H') A' n' U' (var 0))
        (.andI step.andE₁ ((residue_factor_bit_reflect Q' d' (pw p' (smithStateField next 2)) (smithStateField next 3)).iffMpr step.andE₂))
  have finalFact : Γ ⊢[PRAAx] stateExponentBound P p H state := by
    ipra_simpa_inst [I, subst_stateExponentBound, subst_smithElimination] using result
  exact .andI finalFact.andE₁ ((residue_factor_bit_reflect Q d (pw p e) (smithStateField state 3)).iffMp finalFact.andE₂)

/-- The sum of the emitted Smith exponents through all original
matrix rows is at most the original determinant's paid budget. -/
theorem monic_smith_paid_exponent_word_sum (p D S A n H W : PTm k)
    (hpc : Γ ⊢[PRAAx] le one (ap1 primeCode p)) (hD : Γ ⊢[PRAAx] le one D)
    (found : Γ ⊢[PRAAx] lt (firstMonicIrreducibleWord p D) (pw p D)) :
    let q := pw p (succ H)
    let C := monicProductWord q D (prescribedMonicWord p (succ H) D)
    let P := rawPacketFromTensor q D C S
    let U := unitVector P
    (Γ ⊢[PRAAx] smithCanonicalBit (modulus P) (width P) A n ≐ one) →
    (Γ ⊢[PRAAx] smithDeterminantPaid P C p H (smithStateDeterminant P C U (smithState A n zero U)) W) →
    (Γ ⊢[PRAAx] le (smithExponentPrefixSum P C p (succ H) A n U n) H) := by
  intro q C P U reduced paid
  have bound := (monic_smith_paid_elimination_exponent p D S A n H W n hpc hD found (le_refl n) reduced paid).andE₁
  exact le_congr (smith_emitted_sum_eq_register P C p (succ H) A n U n (le_refl n)) (.eqRefl H) bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSmithEliminationExponent
