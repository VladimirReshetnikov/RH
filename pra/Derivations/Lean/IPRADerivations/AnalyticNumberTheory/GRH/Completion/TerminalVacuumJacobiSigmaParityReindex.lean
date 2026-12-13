import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaParityUnpack

/-! Exact reindexing from the four centered Gaussian arrays to the two parity arrays, for arbitrary sample clocks and a sufficiently wide outer square. -/

set_option autoImplicit false
set_option maxHeartbeats 152000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaParityReindex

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
open TerminalVacuumJacobiSigmaParityUnpack (forward_all backward_all)
open TerminalVacuumJacobiSigmaParityArrays (fold_two fold_four)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem equality (p q N c e L H : PTm n) (a b r s : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (hH : Γ ⊢[PRAAx] le one H)
    (fit : Γ ⊢[PRAAx] le (width N L b s) H) :
    let x := parameters p q N c e L H a b r s
    Γ ⊢[PRAAx] sum inputs (lengthIn H) x ≐ sum outputs (lengthOut L) x := by
  have h : Γ ⊢[PRAAx] laws inputs outputs push pull
      (lengthIn H) (lengthOut L) (parameters p q N c e L H a b r s) := by
    unfold laws
    refine .andI ?_ ?_
    · ipra_enter [hi] with [hN,hH] using [subst_parameters,subst_lengthIn,subst_lengthOut,
        TerminalVacuumJacobiSigmaParityInject.subst_forward]
      exact forward_all _ _ _ _ _ _ _ _ _ _ _ _ hN hH hi
    · ipra_enter [hi] with [hN,hH,fit] using [subst_parameters,subst_lengthIn,subst_lengthOut,
        subst_width,TerminalVacuumJacobiSigmaParityInject.subst_backward]
      exact backward_all _ _ _ _ _ _ _ _ _ _ _ _ hN hH fit hi
  exact TerminalVacuumJacobiSigmaParityInject.reindex _ _ _ _ _ _ _ h

def fourSum (f : Bool → Bool → PTm n) :=
  qadd (qadd (f false false) (f false true)) (qadd (f true false) (f true true))

theorem four_congr (f g : Bool → Bool → PTm n)
    (e : ∀ l w, Γ ⊢[PRAAx] f l w ≐ g l w) : Γ ⊢[PRAAx] fourSum f ≐ fourSum g :=
  qadd_congr (qadd_congr (e false false) (e false true))
    (qadd_congr (e true false) (e true true))

def centered (H x : PTm n) :=
  fourSum (fun l w => rowFirst (plane (.sample l w)) H H x)
def transformed (L x : PTm n) :=
  qadd (rowFirst (plane (.product false)) (count L) (count L) x)
    (rowFirst (plane (.product true)) (count L) (count L) x)

theorem input_sum (H x : PTm n)
    (h : Γ ⊢[PRAAx] TerminalVacuumJacobiSigmaParityFlat.stride false x ≐ H)
    (hH : Γ ⊢[PRAAx] le one H) :
    Γ ⊢[PRAAx] sum inputs (lengthIn H) x ≐ centered H x := by
  refine (fold_four (fun l w => flat false (plane (.sample l w))) (H*H) x).eqTrans ?_
  exact four_congr (fun l w => sum (flat false (plane (.sample l w))) (H*H) x)
    (fun l w => rowFirst (plane (.sample l w)) H H x)
    (fun l w => TerminalVacuumJacobiSigmaParityFlat.fold false (plane (.sample l w)) H x h hH)

theorem output_sum (L x : PTm n)
    (h : Γ ⊢[PRAAx] TerminalVacuumJacobiSigmaParityFlat.stride true x ≐ count L) :
    Γ ⊢[PRAAx] sum outputs (lengthOut L) x ≐ transformed L x := by
  have step (o : Bool) := TerminalVacuumJacobiSigmaParityFlat.fold true (plane (.product o)) _ _ h
    (zero_lt_succ _)
  exact (fold_two _ _ _ _).eqTrans (qadd_congr (step false) (step true))

theorem matrices (p q N c e L H : PTm n) (a b r s : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (hH : Γ ⊢[PRAAx] le one H)
    (fit : Γ ⊢[PRAAx] le (width N L b s) H) :
    let x := parameters p q N c e L H a b r s
    Γ ⊢[PRAAx] centered H x ≐ transformed L x := by
  have read (out : Bool) := stride_at out p q N c e L H a b r s (Γ := Γ)
  exact (input_sum H _ (read false) hH).eqSymm.eqTrans
    ((equality p q N c e L H a b r s hN hH fit).eqTrans (output_sum L _ (read true)))

#print axioms equality
#print axioms four_congr
#print axioms input_sum
#print axioms output_sum
#print axioms matrices

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaParityReindex
