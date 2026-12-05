import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Smith.Elimination.HeckeColengthSmithCanonicalBit
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Smith.Elimination.HeckeColengthSmithEliminationWidth

/-! Every computed live iteration retains the original canonical guard. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSmithEliminationCanonical

open_ipra exports
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthSmithCanonicalBit (smithCanonicalBit subst_smithCanonicalBit smith_canonical_bit_reflect)
open HeckeColengthSmithClearing (smithCrossClear)
open HeckeColengthResidueOrderedMinor (orderedResidueMinor)
open HeckeColengthSmithElimination (smithAdvance smithElimination subst_smithElimination
  smithStateField subst_smithStateField smith_state_field_at smith_elimination_zero smith_elimination_succ)
open HeckeColengthSmithEliminationWidth (smith_advance_width smith_elimination_width_succ)
open HeckeColengthSmithGuards (smith_next_matrix_reduced)
open HeckeColengthSmithMatrixMinimum (smithMatrixCells smithMatrixMinimum)
open HeckeColengthSourceMinimum (minimumValuationPosition)

set_option autoImplicit false
set_option maxHeartbeats 830000

variable {k : ℕ} {Γ : List (Fm PTm k)}

/-- The reflected canonical test on the actual running matrix and width. -/
def stateCanonicalBit (P state : PTm k) : PTm k :=
  smithCanonicalBit (modulus P) (width P) (smithStateField state 0) (smithStateField state 1)
ipra_subst stateCanonicalBit [subst_smithCanonicalBit, modulus, width, subst_fstT, subst_sndT, subst_smithStateField]

private theorem state_canonical_congr (P : PTm k) {X Y : PTm k} (eq : Γ ⊢[PRAAx] X ≐ Y) :
    Γ ⊢[PRAAx] stateCanonicalBit P X ≐ stateCanonicalBit P Y := by
  ipra_congr (stateCanonicalBit (var 0) (var 1) : PTm 2) with [.eqRefl P, eq]

/-- Read a canonical state at an equal active width. -/
theorem state_canonical_at_width (P state w : PTm k)
    (hw : Γ ⊢[PRAAx] smithStateField state 1 ≐ w)
    (h : Γ ⊢[PRAAx] stateCanonicalBit P state ≐ one) :
    Γ ⊢[PRAAx] smithCanonicalBit (modulus P) (width P) (smithStateField state 0) w ≐ one := by
  have eq : Γ ⊢[PRAAx] smithCanonicalBit (modulus P) (width P) (smithStateField state 0) w ≐
      stateCanonicalBit P state := by
    unfold stateCanonicalBit
    ipra_congr (smithCanonicalBit (var 0) (var 1) (var 2) (var 3) : PTm 4)
      with [.eqRefl _, .eqRefl _, .eqRefl _, hw.eqSymm]
  exact eq.eqTrans h

/-- A program step transfers the canonical matrix bit from its exact
initial matrix to the returned state. -/
theorem smith_advance_canonical (P C p H A m e V : PTm k)
    (hp : Γ ⊢[PRAAx] le one p) (hd : Γ ⊢[PRAAx] le one (width P))
    (prec : Γ ⊢[PRAAx] modulus P ≐ pw p H)
    (input : Γ ⊢[PRAAx] smithCanonicalBit (modulus P) (width P) A (succ m) ≐ one) :
    Γ ⊢[PRAAx] stateCanonicalBit P (smithAdvance P C p H A m e V) ≐ one := by
  let n := succ m
  let Q := modulus P
  let d := width P
  let Z := smithMatrixCells A n
  let s := minimumValuationPosition p H d Z (n*n)
  let a := quo s d
  let r := quo a n
  let c := rem a n
  let X := smithCrossClear P C A r c n
  let R := orderedResidueMinor X m r c
  let next := smithAdvance P C p H A m e V
  have fact := (smith_canonical_bit_reflect Q d A n).iffMp input
  have canon := (smith_canonical_bit_reflect Q d R m).iffMpr (smith_next_matrix_reduced P C p H A m hp hd prec fact)
  have mat : Γ ⊢[PRAAx] smithStateField next 0 ≐ R := smith_state_field_at R m _ _ 0
  have len : Γ ⊢[PRAAx] smithStateField next 1 ≐ m := smith_advance_width P C p H A m e V
  refine (?_ : Γ ⊢[PRAAx] stateCanonicalBit P next ≐ smithCanonicalBit Q d R m).eqTrans canon
  unfold stateCanonicalBit
  ipra_congr (smithCanonicalBit (var 0) (var 1) (var 2) (var 3) : PTm 4)
    with [.eqRefl Q, .eqRefl d, mat, len]

/-- The actual bounded iteration carries its previous canonical
certificate to every step within the original width. -/
theorem smith_elimination_canonical (P C p H A n U N : PTm k)
    (hp : Γ ⊢[PRAAx] le one p) (hd : Γ ⊢[PRAAx] le one (width P))
    (prec : Γ ⊢[PRAAx] modulus P ≐ pw p H) (hN : Γ ⊢[PRAAx] le N n)
    (input : Γ ⊢[PRAAx] smithCanonicalBit (modulus P) (width P) A n ≐ one) :
    Γ ⊢[PRAAx] stateCanonicalBit P (smithElimination P C p H A n U N) ≐ one := by
  let I : Fm PTm (k+1) := stateCanonicalBit (Syn.shift P)
    (smithElimination (Syn.shift P) (Syn.shift C) (Syn.shift p) (Syn.shift H)
      (Syn.shift A) (Syn.shift n) (Syn.shift U) (var 0)) ≐ one
  have hp' := hp.shift; have hd' := hd.shift; have prec' := prec.shift; have hN' := hN.shift
  have result : Γ ⊢[PRAAx] I.subst (Syn.inst N) := by
    refine qfIndUpTo N trivial ?_ ?_
    · have read : Γ ⊢[PRAAx] stateCanonicalBit P (HeckeColengthSmithElimination.smithState A n zero U) ≐
          smithCanonicalBit (modulus P) (width P) A n := by
        unfold stateCanonicalBit
        ipra_congr (smithCanonicalBit (var 0) (var 1) (var 2) (var 3) : PTm 4)
          with [.eqRefl (modulus P), .eqRefl (width P), smith_state_field_at A n zero U 0, smith_state_field_at A n zero U 1]
      ipra_simpa_inst [I, Fm.subst_eq, subst_stateCanonicalBit, subst_smithElimination,
        ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero] using
        (state_canonical_congr P (smith_elimination_zero (Γ := Γ) P C p H A n U)).eqTrans (read.eqTrans input)
    · refine .impI ?_
      let Δ0 := lt (var 0) (Syn.shift N) :: I :: Γ.map Fm.shift
      have ltN0 : Δ0 ⊢[PRAAx] lt (var 0) (Syn.shift N) := Prf.hyp0
      have hI : Δ0 ⊢[PRAAx] I := Prf.hyp0.wk
      simp only [I, Fm.subst_eq, subst_stateCanonicalBit, subst_smithElimination,
        Syn.subst_var, Syn.repl_zero, subst_repl_shift, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]
      simp [Δ0, I, Fm.shift, Syn.shift] at hp' hd' prec' hN' ltN0 hI ⊢
      exact (state_canonical_congr _ (smith_elimination_succ _ _ _ _ _ _ _ (var 0))).eqTrans
        (smith_advance_canonical _ _ _ _ _ _ _ _ hp'.wk.wk hd'.wk.wk prec'.wk.wk
          (state_canonical_at_width _ _ _
            (smith_elimination_width_succ _ _ _ _ _ _ _ (var 0) (lt_of_lt_of_le ltN0 hN'.wk.wk)) hI))
  ipra_simpa_inst [I, Fm.subst_eq, subst_stateCanonicalBit, subst_smithElimination,
    ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero] using result

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSmithEliminationCanonical
