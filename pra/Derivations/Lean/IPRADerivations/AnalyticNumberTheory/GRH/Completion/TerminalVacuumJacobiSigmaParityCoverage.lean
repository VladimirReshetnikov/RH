import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaParityEdges

/-! The skew cutoff discards only zeros and every parity cell occurs in the bounded source array. -/

set_option autoImplicit false
set_option maxHeartbeats 145000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaParityCoverage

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
open TerminalVacuumJacobiSigmaParityEdges (forward_hit backward_hit)
open TerminalVacuumJacobiSigmaParityMask (excess fits_of_zero remove_term)
open TerminalVacuumJacobiIndex (mode)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem input (left right : Bool) (p q N c e L H j k : PTm n) (a b r s : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (hH : Γ ⊢[PRAAx] le one H)
    (hk : Γ ⊢[PRAAx] lt k H) :
    Γ ⊢[PRAAx] forward inputs push pull (lengthOut L) (source H j k (bit left) (bit right))
      (parameters p q N c e L H a b r s) := by
  let x := mode left N b j
  let y := mode right N s k
  refine .orE (zero_or_succ (excess L x y)) ?_ ?_
  · ipra_branch kept with [hN,hH,hk]
    have z := TerminalVacuumJacobiSigmaParitySource.position L x y (fits_of_zero L x y kept)
    exact .orE z.andE₂.andE₂
      (forward_hit false left right p q N c e L H _ _ j k a b r s hN.wk hH.wk
        z.andE₁.wk z.andE₂.andE₁.wk hk.wk Prf.hyp0)
      (forward_hit true left right p q N c e L H _ _ j k a b r s hN.wk hH.wk
        z.andE₁.wk z.andE₂.andE₁.wk hk.wk Prf.hyp0)
  · ipra_branch off with [hH,hk]
    have f (o : Bool → Bool → Op) := before_at o left right p q N c e L H j k a b r s hH hk
    exact .orI₁ (.andI ((f Op.index).eqTrans (drop_index L x y off))
      ((f Op.sample).eqTrans (remove_term L x y _ off)))

theorem output (odd : Bool) (p q N c e L H t u : PTm n) (a b r s : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (hH : Γ ⊢[PRAAx] le one H)
    (fit : Γ ⊢[PRAAx] le (width N L b s) H)
    (ht : Γ ⊢[PRAAx] lt t (count L)) (hu : Γ ⊢[PRAAx] lt u (count L)) :
    Γ ⊢[PRAAx] backward inputs outputs push pull (lengthIn H) (target L t u (bit odd))
      (parameters p q N c e L H a b r s) := by
  have z := TerminalVacuumJacobiSigmaParityTarget.position odd N L t u b s ht hu
  have hj := le_trans z.andE₁.andE₁ fit
  have hk := le_trans z.andE₁.andE₂ fit
  refine .orE z.andE₂ (.orE Prf.hyp0 ?_ ?_) (.orE Prf.hyp0 ?_ ?_)
  · exact backward_hit odd false false p q N c e L H t u _ _ a b r s hN.wk.wk hH.wk.wk
      ht.wk.wk hu.wk.wk hj.wk.wk hk.wk.wk Prf.hyp0
  · exact backward_hit odd false true p q N c e L H t u _ _ a b r s hN.wk.wk hH.wk.wk
      ht.wk.wk hu.wk.wk hj.wk.wk hk.wk.wk Prf.hyp0
  · exact backward_hit odd true false p q N c e L H t u _ _ a b r s hN.wk.wk hH.wk.wk
      ht.wk.wk hu.wk.wk hj.wk.wk hk.wk.wk Prf.hyp0
  · exact backward_hit odd true true p q N c e L H t u _ _ a b r s hN.wk.wk hH.wk.wk
      ht.wk.wk hu.wk.wk hj.wk.wk hk.wk.wk Prf.hyp0

#print axioms input
#print axioms output

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaParityCoverage
