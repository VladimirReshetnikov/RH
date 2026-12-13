import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaParityCoverage

/-! Unpack arbitrary bounded source and destination indices before using the signed correspondence. -/

set_option autoImplicit false
set_option maxHeartbeats 125000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaParityUnpack

open_ipra
open LeanProofs.IPRA.Analysis
open TerminalVacuumJacobiSigmaParityInterleave (tag subst_tag bit_bound interleave inst_congr)
open TerminalVacuumJacobiSigmaParityInverse (bit)
open TerminalVacuumJacobiSigmaParityRank (count subst_count)
open TerminalVacuumJacobiSigmaParityCut (args subst_args)
open TerminalVacuumJacobiSigmaParityRoute (send receive subst_send subst_receive subst_rowIndex subst_colIndex)
open TerminalVacuumJacobiSigmaParityCell (value)
open TerminalVacuumJacobiSigmaParityBoundary (clippedCell subst_clippedCell)
open TerminalVacuumJacobiSigmaParityOrdinal (source target lengthIn lengthOut source_bound target_bound
  subst_source subst_target subst_lengthIn subst_lengthOut)
open TerminalVacuumJacobiSigmaParityProgram (Op parameters subst_parameters plane plane_at)
open GaussianRationalFlatMatrixSum (flatBody flat_body_at flatSum flat_eq_row_first)
open GaussianRationalFubini (rowFirst)
open GaussianRationalFiniteSum (sum)
open GaussianRationalHorner (qadd qzero)
open GaussianRationalSyntheticDivision (qadd_congr)
open TerminalVacuumJacobiSigmaParityFlat (flat dimension stride_at)
open TerminalVacuumJacobiSigmaParityInterleave (read)
local notation "AB" => GaussianRationalFiniteSum.addBody
open TerminalVacuumJacobiSigmaParityArrays (before after before_at after_at)
open TerminalVacuumJacobiSigmaParityTarget (hit)
open TerminalVacuumJacobiSigmaParityRoute (send_hit receive_hit drop_index)
open TerminalVacuumJacobiSigmaParityInject (forward backward laws)
open TerminalVacuumJacobiSigmaParityRadius (width subst_width)
local notation "inputs" => before Op.sample
local notation "outputs" => after Op.product
local notation "push" => before Op.index
local notation "pull" => after Op.inverse
open TerminalVacuumJacobiSigmaParityInject (subst_forward subst_backward)
open TerminalVacuumJacobiSigmaParityOrdinal (split_bit decompose)
open TerminalVacuumJacobiSigmaParityCoverage (input output)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem move_left (f p q : PTm 2) (N x : PTm n) {i j : PTm n}
    (e : Γ ⊢[PRAAx] i ≐ j) (h : Γ ⊢[PRAAx] forward f p q N j x) :
    Γ ⊢[PRAAx] forward f p q N i x := by
  ipra_eqSubsts (forward f p q (var 0) (var 1) (var 2) : Fm PTm 3)
    with [.eqRefl N,e.eqSymm,.eqRefl x] from h

private theorem move_right (f g p q : PTm 2) (M x : PTm n) {i j : PTm n}
    (e : Γ ⊢[PRAAx] i ≐ j) (h : Γ ⊢[PRAAx] backward f g p q M j x) :
    Γ ⊢[PRAAx] backward f g p q M i x := by
  ipra_eqSubsts (backward f g p q (var 0) (var 1) (var 2) : Fm PTm 3)
    with [.eqRefl M,e.eqSymm,.eqRefl x] from h

private theorem left_bit (w : Bool) (p q N c e L H i : PTm n) (a b r s : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (hH : Γ ⊢[PRAAx] le one H)
    (hi : Γ ⊢[PRAAx] lt i (two*(H*H))) :
    Γ ⊢[PRAAx] forward inputs push pull (lengthOut L) (tag i (bit w))
      (parameters p q N c e L H a b r s) := by
  have h := split_bit _ _ hi
  have z := decompose H H _ hH h.andE₁
  have part (l : Bool) := TerminalVacuumJacobiSigmaParityCoverage.input l w p q N c e L H
    (quo (quo i two) H) (rem (quo i two) H) a b r s hN hH z.andE₂.andE₁
  refine .orE h.andE₂ ?_ ?_
  · have e := congrAdd (congrMul (.eqRefl two) z.andE₂.andE₂) (.eqRefl (bit false))
    exact move_left _ _ _ _ _ (congrAdd (congrMul (.eqRefl two)
      (Prf.hyp0.eqTrans e.wk)) (.eqRefl (bit w))) (part false).wk
  · have e := congrAdd (congrMul (.eqRefl two) z.andE₂.andE₂) (.eqRefl (bit true))
    exact move_left _ _ _ _ _ (congrAdd (congrMul (.eqRefl two)
      (Prf.hyp0.eqTrans e.wk)) (.eqRefl (bit w))) (part true).wk

theorem forward_all (p q N c e L H i : PTm n) (a b r s : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (hH : Γ ⊢[PRAAx] le one H)
    (hi : Γ ⊢[PRAAx] lt i (lengthIn H)) :
    Γ ⊢[PRAAx] forward inputs push pull (lengthOut L) i (parameters p q N c e L H a b r s) := by
  have h := split_bit (two*(H*H)) i hi
  have part (w : Bool) := left_bit w p q N c e L H _ a b r s hN hH h.andE₁
  exact .orE h.andE₂ (move_left _ _ _ _ _ Prf.hyp0 (part false).wk)
    (move_left _ _ _ _ _ Prf.hyp0 (part true).wk)

theorem backward_all (p q N c e L H i : PTm n) (a b r s : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (hH : Γ ⊢[PRAAx] le one H)
    (fit : Γ ⊢[PRAAx] le (width N L b s) H)
    (hi : Γ ⊢[PRAAx] lt i (lengthOut L)) :
    Γ ⊢[PRAAx] backward inputs outputs push pull (lengthIn H) i (parameters p q N c e L H a b r s) := by
  have h := split_bit (count L*count L) i hi
  have z := decompose (count L) _ _ (zero_lt_succ _) h.andE₁
  have part (o : Bool) := TerminalVacuumJacobiSigmaParityCoverage.output o p q N c e L H _ _ a b r s
    hN hH fit z.andE₁ z.andE₂.andE₁
  refine .orE h.andE₂ ?_ ?_
  · have e := congrAdd (congrMul (.eqRefl two) z.andE₂.andE₂) (.eqRefl (bit false))
    exact move_right _ _ _ _ _ _ (Prf.hyp0.eqTrans e.wk) (part false).wk
  · have e := congrAdd (congrMul (.eqRefl two) z.andE₂.andE₂) (.eqRefl (bit true))
    exact move_right _ _ _ _ _ _ (Prf.hyp0.eqTrans e.wk) (part true).wk

#print axioms forward_all
#print axioms backward_all

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaParityUnpack
