import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullDegreeMarkBlock

/-! The homogeneous evaluation used in the transpose criterion equals
the consecutive block sum of the transformed polynomial power. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.DegreeMark

open_ipra
open LeanProofs.IPRA.Analysis

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem part_block (W A N h d U : PTm 1) (x J w : PTm n)
    (hw : Γ ⊢[PRAAx] rationalSupport (inst1 W x) (inst1 N x) (inst1 d x) (inst1 U x))
    (ha : Γ ⊢[PRAAx] rationalSupport (inst1 A x) (inst1 N x) (inst1 d x) (inst1 U x))
    (hj : Γ ⊢[PRAAx] le J (pw (succ (inst1 d x)) (inst1 U x))) :
    Γ ⊢[PRAAx] part (slice (orderFamily W A N h) d U) x (inst1 d x) (inst1 U x) J w ≐
      evaluatedBlock (inst1 W x) (inst1 A x) (inst1 N x) (inst1 h x) (inst1 d x) (inst1 U x) J w := by
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hi] with [hw,ha,hj] using [subst_pairT,subst_partData,subst_blockData,
    subst_transform,subst_inst1,subst_rationalSupport,pw,subst_ap2]
  refine (part_at _ _ _ _ _ _).eqTrans (Prf.eqTrans ?_ (block_at _ _ _ _ _ _ _).eqSymm)
  rw [termCoefficient,slice_at,order_family_at]
  exact block_term _ _ _ _ _ _ _ _ hw ha (lt_of_lt_of_le hi hj)

theorem marked_part_block {Δ : List (Fm PTm 1)} (W A N h d U J w : PTm 1)
    (hw : Δ ⊢[PRAAx] rationalSupport W N d U) (ha : Δ ⊢[PRAAx] rationalSupport A N d U)
    (hj : Δ ⊢[PRAAx] le J (pw (succ d) U)) :
    Δ ⊢[PRAAx] markedPart W A N h d U J w ≐ evaluatedBlock W A N h d U J w := by
  have e := part_block (Γ := Δ) W A N h d U (var 0 : PTm 1) J w
  simp only [slot_inst] at e
  exact e hw ha hj

#print axioms part_block
#print axioms marked_part_block

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.DegreeMark
