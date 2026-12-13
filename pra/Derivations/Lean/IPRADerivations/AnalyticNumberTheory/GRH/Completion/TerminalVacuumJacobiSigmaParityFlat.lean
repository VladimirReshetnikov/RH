import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaParityProgram

/-! Read a row-major matrix with its stride drawn from the common program data. -/

set_option autoImplicit false
set_option maxHeartbeats 115000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaParityFlat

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

variable {n : ℕ} {Γ : List (Fm PTm n)}

def stride (out : Bool) (x : PTm n) := if out then sndT (fstT x) else fstT (fstT x)
def dimension (out : Bool) (L H : PTm n) := if out then count L else H
def flat (out : Bool) (a : PTm 3) : PTm 2 :=
  inst2 (flatBody a) (var 0) (pairT (stride out (var 1)) (var 1))

@[simp] theorem subst_stride {m : ℕ} (σ : Fin n → PTm m) (out : Bool) (x : PTm n) :
    Syn.subst σ (stride out x) = stride out (Syn.subst σ x) := by
  cases out <;> simp only [stride,Bool.false_eq_true,if_false,if_true,subst_fstT,subst_sndT]

theorem stride_at (out : Bool) (p q N c e L H : PTm n) (a b r s : ZT n) :
    Γ ⊢[PRAAx] stride out (parameters p q N c e L H a b r s) ≐ dimension out L H := by
  cases out
  · exact (congrFst (fst_pair _ _)).eqTrans (fst_pair _ _)
  · exact (congrSnd (fst_pair _ _)).eqTrans (snd_pair _ _)

theorem lookup (out : Bool) (a : PTm 3) (D i x : PTm n) (h : Γ ⊢[PRAAx] stride out x ≐ D) :
    Γ ⊢[PRAAx] inst2 (flat out a) i x ≐ inst2 (flatBody a) i (pairT D x) := by
  change Γ ⊢[PRAAx] Syn.subst ![i,x] (flat out a) ≐ _
  simp only [flat,subst_inst2,subst_pairT,subst_stride,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  exact TerminalVacuumJacobiSigmaParityInterleave.inst_congr _ (.eqRefl _) (congrPairT h (.eqRefl _))

theorem at_index (out : Bool) (op : Op) (p q N c e L H i j : PTm n) (a b r s : ZT n)
    (hD : Γ ⊢[PRAAx] le one (dimension out L H))
    (hj : Γ ⊢[PRAAx] lt j (dimension out L H)) :
    Γ ⊢[PRAAx] inst2 (flat out (plane op)) (dimension out L H*i+j) (parameters p q N c e L H a b r s) ≐
      TerminalVacuumJacobiSigmaParityProgram.eval op p q N c e L H i j a b r s := by
  let D := dimension out L H
  have div := div_mod_unique_at (Common.pos_of_one_le hD) (.eqRefl (D*i+j)) hj
  refine (lookup out _ D _ _ (stride_at _ _ _ _ _ _ _ _ _ _ _ _)).eqTrans ?_
  exact (flat_body_at _ _ _ _).eqTrans ((congrInst3 _ div.andE₁ div.andE₂ (.eqRefl _)).eqTrans
    (plane_at op p q N c e L H i j a b r s))

theorem fold (out : Bool) (a : PTm 3) (D x : PTm n) (h : Γ ⊢[PRAAx] stride out x ≐ D)
    (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] sum (flat out a) (D*D) x ≐ rowFirst a D D x := by
  refine Prf.eqTrans ?_ (flat_eq_row_first a D D x hD)
  unfold flatSum
  ipra_qsum_congr [_hi] with [h] using [subst_stride]
  exact lookup _ _ _ _ _ h

#print axioms stride_at
#print axioms lookup
#print axioms at_index
#print axioms fold

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaParityFlat
