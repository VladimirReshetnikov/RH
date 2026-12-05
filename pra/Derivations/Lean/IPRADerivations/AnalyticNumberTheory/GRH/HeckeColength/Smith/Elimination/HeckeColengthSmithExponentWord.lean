import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Smith.Elimination.HeckeColengthSmithEliminationWidth

/-! Emit the exponents of the same computed states and identify their
literal sum with the running register. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSmithExponentWord

open_ipra exports
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence subst_sequence sequence_decode)
open HeckeColengthPackedMinor (width)
open HeckeColengthSmithElimination (smithElimination subst_smithElimination smithStateField subst_smithStateField
  smith_state_field_at smith_state_field_congr smith_elimination_zero smith_elimination_succ)
open HeckeColengthSmithEliminationWidth (smith_elimination_width)
open HeckeColengthSmithMatrixMinimum (smithMatrixMinimum subst_smithMatrixMinimum)

set_option autoImplicit false
set_option maxHeartbeats 810000

variable {k : ℕ} {Γ : List (Fm PTm k)}

/-- The exponent emitted at a position is the minimum on the actual
matrix computed by the preceding elimination steps. -/
def smithEmittedExponent (P C p H A n U i : PTm k) : PTm k :=
  let state := smithElimination P C p H A n U i
  smithMatrixMinimum p H (width P) (smithStateField state 0) (smithStateField state 1)
ipra_subst smithEmittedExponent [subst_smithElimination, subst_smithMatrixMinimum, subst_smithStateField,
  width, subst_fstT, subst_sndT]

private def emitsData (P C p H A n U : PTm k) : PTm k := pairVector 6 ![P,C,p,H,A,n,U]
ipra_subst emitsData [pairVector, subst_pairT]

private def emitsBody : PTm 2 :=
  let x := var 1
  smithEmittedExponent (pairVectorField 6 x 0) (pairVectorField 6 x 1) (pairVectorField 6 x 2)
    (pairVectorField 6 x 3) (pairVectorField 6 x 4) (pairVectorField 6 x 5) (pairVectorField 6 x 6) (var 0)

private theorem emits_body_at (P C p H A n U i : PTm k) :
    Γ ⊢[PRAAx] inst2 emitsBody i (emitsData P C p H A n U) ≐ smithEmittedExponent P C p H A n U i := by
  simp only [emitsBody, emitsData, inst2, subst_smithEmittedExponent, subst_pairVectorField, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  let f := pairVectorField_eq (Γ := Γ) 6 ![P,C,p,H,A,n,U] (.eqRefl _)
  ipra_congr (smithEmittedExponent (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) : PTm 8)
    with [f 0, f 1, f 2, f 3, f 4, f 5, f 6, .eqRefl i]

/-- Pack the exponents in their computed elimination order. -/
def smithExponentWord (P C p H A n U : PTm k) : PTm k :=
  sequence emitsBody n (emitsData P C p H A n U)
ipra_subst smithExponentWord [subst_sequence, subst_emitsData]

/-- Each emitted digit is the minimum of the same running matrix. -/
theorem smith_exponent_word_at (P C p H A n U i : PTm k) (hi : Γ ⊢[PRAAx] lt i n) :
    Γ ⊢[PRAAx] entry (smithExponentWord P C p H A n U) i ≐ smithEmittedExponent P C p H A n U i :=
  (sequence_decode emitsBody hi).eqTrans (emits_body_at P C p H A n U i)

/-- Sum the same emitted basis exponents over the requested prefix. -/
def smithExponentPrefixSum (P C p H A n U N : PTm k) : PTm k :=
  ap2 (sumF emitsBody) N (emitsData P C p H A n U)
ipra_subst smithExponentPrefixSum [subst_ap2, subst_emitsData]

private theorem smith_exponent_register_succ (P C p H A n U i : PTm k) (hi : Γ ⊢[PRAAx] lt i n) :
    Γ ⊢[PRAAx] smithStateField (smithElimination P C p H A n U (succ i)) 2 ≐
      smithStateField (smithElimination P C p H A n U i) 2 + smithEmittedExponent P C p H A n U i := by
  let state := smithElimination P C p H A n U i
  let M := smithStateField state 0
  let w := smithStateField state 1
  let e := smithStateField state 2
  let V := smithStateField state 3
  let m := pred w
  let D := width P
  have widthEq := smith_elimination_width (Γ := Γ) P C p H A n U i
  have positive : Γ ⊢[PRAAx] le one w :=
    le_congr (.eqRefl one) (widthEq.eqTrans (Common.monus_succ_of_lt hi)).eqSymm
      (Order.succ_le_succ (zero_le (monus n (succ i))))
  have next := smith_state_field_congr 2 (smith_elimination_succ (Γ := Γ) P C p H A n U i)
  have read : Γ ⊢[PRAAx] smithStateField (HeckeColengthSmithElimination.smithAdvance P C p H M m e V) 2 ≐
      e+smithMatrixMinimum p H D M (succ m) := smith_state_field_at _ m _ _ 2
  have minimum : Γ ⊢[PRAAx] smithMatrixMinimum p H D M (succ m) ≐ smithEmittedExponent P C p H A n U i := by
    change Γ ⊢[PRAAx] smithMatrixMinimum p H D M (succ m) ≐ smithMatrixMinimum p H D M w
    ipra_congr (smithMatrixMinimum (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
      with [.eqRefl p, .eqRefl H, .eqRefl D, .eqRefl M, (Common.pos_of_one_le positive).eqSymm]
  exact next.eqTrans (read.eqTrans (congrAdd (.eqRefl e) minimum))

/-- The exact exponent register is the sum of the emitted word over
the live prefix, including the full original width. -/
theorem smith_emitted_sum_eq_register (P C p H A n U N : PTm k)
    (hN : Γ ⊢[PRAAx] le N n) :
    Γ ⊢[PRAAx] smithStateField (smithElimination P C p H A n U N) 2 ≐ smithExponentPrefixSum P C p H A n U N := by
  let I : Fm PTm (k+1) :=
    smithStateField (smithElimination (Syn.shift P) (Syn.shift C) (Syn.shift p) (Syn.shift H)
      (Syn.shift A) (Syn.shift n) (Syn.shift U) (var 0)) 2 ≐
    smithExponentPrefixSum (Syn.shift P) (Syn.shift C) (Syn.shift p) (Syn.shift H)
      (Syn.shift A) (Syn.shift n) (Syn.shift U) (var 0)
  have hN' := hN.shift
  have upto : Γ ⊢[PRAAx] I.subst (Syn.inst N) := by
    refine qfIndUpTo N trivial ?_ ?_
    · have initial : Γ ⊢[PRAAx] smithStateField (smithElimination P C p H A n U zero) 2 ≐
          smithExponentPrefixSum P C p H A n U zero :=
        (smith_state_field_congr 2 (smith_elimination_zero P C p H A n U)).eqTrans
          ((smith_state_field_at A n zero U 2).eqTrans (sum_zero emitsBody (emitsData P C p H A n U)).eqSymm)
      ipra_simpa_inst [I, Fm.subst_eq, subst_smithStateField, subst_smithElimination,
        subst_smithExponentPrefixSum] using initial
    · refine .impI ?_
      let Δ0 := lt (var 0) (Syn.shift N) :: I :: Γ.map Fm.shift
      have ltN0 : Δ0 ⊢[PRAAx] lt (var 0) (Syn.shift N) := Prf.hyp0
      have hI : Δ0 ⊢[PRAAx] I := Prf.hyp0.wk
      simp only [I, Fm.subst_eq, subst_smithStateField, subst_smithElimination,
        subst_smithExponentPrefixSum, Syn.subst_var, Syn.repl_zero, subst_repl_shift]
      simp [Δ0, I, Fm.shift, Syn.shift] at hN' ltN0 hI ⊢
      exact (smith_exponent_register_succ _ _ _ _ _ _ _ (var 0) (lt_of_lt_of_le ltN0 hN'.wk.wk)).eqTrans
        ((congrAdd hI (.eqRefl _)).eqTrans
          ((sum_succ emitsBody (var 0) _).eqTrans (congrAdd (.eqRefl _) (emits_body_at _ _ _ _ _ _ _ (var 0)))).eqSymm)
  ipra_simpa_inst [I, Fm.subst_eq, subst_smithStateField, subst_smithElimination,
    subst_smithExponentPrefixSum] using upto

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSmithExponentWord
