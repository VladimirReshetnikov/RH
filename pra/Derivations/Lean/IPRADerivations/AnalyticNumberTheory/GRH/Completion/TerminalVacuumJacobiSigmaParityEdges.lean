import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaParityArrays

/-! Every matched pair satisfies both inverse laws and carries exactly the same Gaussian rational value. -/

set_option autoImplicit false
set_option maxHeartbeats 115000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaParityEdges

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

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem match_pair (odd left right : Bool) (p q N c e L H t u j k : PTm n) (a b r s : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (hH : Γ ⊢[PRAAx] le one H)
    (ht : Γ ⊢[PRAAx] lt t (count L)) (hu : Γ ⊢[PRAAx] lt u (count L))
    (hk : Γ ⊢[PRAAx] lt k H) (h : Γ ⊢[PRAAx] hit odd left right N L t u j k b s) :
    let x := parameters p q N c e L H a b r s
    let i := source H j k (bit left) (bit right)
    let z := target L t u (bit odd)
    Γ ⊢[PRAAx] (inst2 push i x ≐ z) ⋏ (inst2 pull z x ≐ i) ⋏
      (inst2 inputs i x ≐ inst2 outputs z x) := by
  intro x i z
  have f (o : Bool → Bool → Op) := before_at o left right p q N c e L H j k a b r s hH hk
  have g (o : Bool → Op) := after_at o odd p q N c e L H t u a b r s hu
  exact .andI ((f Op.index).eqTrans (send_hit _ _ _ _ _ _ _ _ _ _ _ ht hu h))
    (.andI ((g Op.inverse).eqTrans (receive_hit _ _ _ _ _ _ _ _ _ _ _ _ h))
      ((f Op.sample).eqTrans ((TerminalVacuumJacobiSigmaParityCell.read
        odd left right p q N c e L t u j k a b r s hN ht hu h).eqTrans (g Op.product).eqSymm)))

theorem forward_hit (odd left right : Bool) (p q N c e L H t u j k : PTm n) (a b r s : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (hH : Γ ⊢[PRAAx] le one H)
    (ht : Γ ⊢[PRAAx] lt t (count L)) (hu : Γ ⊢[PRAAx] lt u (count L))
    (hk : Γ ⊢[PRAAx] lt k H) (h : Γ ⊢[PRAAx] hit odd left right N L t u j k b s) :
    Γ ⊢[PRAAx] forward inputs push pull (lengthOut L) (source H j k (bit left) (bit right))
      (parameters p q N c e L H a b r s) := by
  have z := match_pair odd left right p q N c e L H t u j k a b r s hN hH ht hu hk h
  exact .orI₂ (.andI (lt_congr z.andE₁.eqSymm (.eqRefl _) (target_bound odd L t u ht hu))
    ((TerminalVacuumJacobiSigmaParityInterleave.inst_congr _ z.andE₁ (.eqRefl _)).eqTrans z.andE₂.andE₁))

theorem backward_hit (odd left right : Bool) (p q N c e L H t u j k : PTm n) (a b r s : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (hH : Γ ⊢[PRAAx] le one H)
    (ht : Γ ⊢[PRAAx] lt t (count L)) (hu : Γ ⊢[PRAAx] lt u (count L))
    (hj : Γ ⊢[PRAAx] lt j H) (hk : Γ ⊢[PRAAx] lt k H)
    (h : Γ ⊢[PRAAx] hit odd left right N L t u j k b s) :
    Γ ⊢[PRAAx] backward inputs outputs push pull (lengthIn H) (target L t u (bit odd))
      (parameters p q N c e L H a b r s) := by
  have z := match_pair odd left right p q N c e L H t u j k a b r s hN hH ht hu hk h
  have e := z.andE₂.andE₁
  exact .andI (lt_congr e.eqSymm (.eqRefl _) (source_bound left right H j k hj hk))
    (.andI ((TerminalVacuumJacobiSigmaParityInterleave.inst_congr _ e (.eqRefl _)).eqTrans z.andE₁)
      ((TerminalVacuumJacobiSigmaParityInterleave.inst_congr _ e (.eqRefl _)).eqTrans z.andE₂.andE₂))

#print axioms match_pair
#print axioms forward_hit
#print axioms backward_hit

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaParityEdges
