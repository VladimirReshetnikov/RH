import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaParityFlat

/-! The four source directions and two target parities now have literal summation programs and numerical addresses. -/

set_option autoImplicit false
set_option maxHeartbeats 140000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaParityArrays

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

variable {n : ℕ} {Γ : List (Fm PTm n)}

def quartet (f : Bool → Bool → PTm 2) :=
  interleave (interleave (f false false) (f true false)) (interleave (f false true) (f true true))

def before (op : Bool → Bool → Op) :=
  quartet (fun l r => flat false (plane (op l r)))

def after (op : Bool → Op) :=
  interleave (flat true (plane (op false))) (flat true (plane (op true)))

theorem quartet_at (f : Bool → Bool → PTm 2) (l r : Bool) (i x : PTm n) :
    Γ ⊢[PRAAx] inst2 (quartet f) (tag (tag i (bit l)) (bit r)) x ≐ inst2 (f l r) i x := by
  refine (read _ _ r _ _).eqTrans ?_
  cases l <;> cases r
  · exact read _ _ false _ _
  · exact read _ _ false _ _
  · exact read _ _ true _ _
  · exact read _ _ true _ _

theorem before_at (op : Bool → Bool → Op) (l w : Bool) (p q N c e L H j k : PTm n)
    (a b r s : ZT n) (hH : Γ ⊢[PRAAx] le one H) (hk : Γ ⊢[PRAAx] lt k H) :
    Γ ⊢[PRAAx] inst2 (before op) (source H j k (bit l) (bit w))
      (parameters p q N c e L H a b r s) ≐
      TerminalVacuumJacobiSigmaParityProgram.eval (op l w) p q N c e L H j k a b r s :=
  (quartet_at _ l w _ _).eqTrans
    (TerminalVacuumJacobiSigmaParityFlat.at_index false _ p q N c e L H j k a b r s hH hk)

theorem after_at (op : Bool → Op) (o : Bool) (p q N c e L H t u : PTm n)
    (a b r s : ZT n) (hu : Γ ⊢[PRAAx] lt u (count L)) :
    Γ ⊢[PRAAx] inst2 (after op) (target L t u (bit o))
      (parameters p q N c e L H a b r s) ≐
      TerminalVacuumJacobiSigmaParityProgram.eval (op o) p q N c e L H t u a b r s := by
  refine (read _ _ o _ _).eqTrans ?_
  have z := TerminalVacuumJacobiSigmaParityFlat.at_index true (op o)
    p q N c e L H t u a b r s (zero_lt_succ _) hu
  cases o <;> exact z

private theorem shuffle (a b c d : PTm n) :
    Γ ⊢[PRAAx] qadd (qadd a c) (qadd b d) ≐ qadd (qadd a b) (qadd c d) := by
  ipra_gauss_eq

theorem fold_two (f g : PTm 2) (N x : PTm n) :
    Γ ⊢[PRAAx] sum (interleave f g) (two*N) x ≐ qadd (sum f N x) (sum g N x) :=
  (TerminalVacuumJacobiSigmaParityInterleave.fold _ _ _ _).eqTrans
    (GaussianRationalFiniteSum.sum_add _ _ _ _)

theorem fold_four (f : Bool → Bool → PTm 2) (N x : PTm n) :
    let part := fun l w => sum (f l w) N x
    Γ ⊢[PRAAx] sum (quartet f) (two*(two*N)) x ≐
      qadd (qadd (part false false) (part false true)) (qadd (part true false) (part true true)) :=
  (fold_two _ _ _ _).eqTrans ((qadd_congr (fold_two _ _ _ _) (fold_two _ _ _ _)).eqTrans
    (shuffle _ _ _ _))

#print axioms quartet_at
#print axioms before_at
#print axioms after_at
#print axioms fold_two
#print axioms fold_four

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaParityArrays
