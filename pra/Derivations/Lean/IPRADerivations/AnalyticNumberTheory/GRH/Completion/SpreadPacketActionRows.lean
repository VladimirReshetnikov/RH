import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadPacketActionRead

/-! Compile packet translates from one address program and a permutation of the class index. A composition rule on classes gives the full Gaussian transport equation for all translated packets, with no entry estimates. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPacketAction

open_ipra
open LeanProofs.IPRA.Analysis
open HeckeColengthFiniteInvolution (boundedLeftInverse subst_boundedLeftInverse)
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open SpreadRestriction (select subst_select select_at image)
open SpreadGreedyStack (target subst_target)
open SpreadTranslatedUnitary (carries)
open SpreadTranslatedTable (translate subst_translate)
open SpreadMatrixTrace (same subst_same)
open TerminalLatticeSample (packetProgram)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def byClass (P : PTm 3) (r : PTm 2) : PTm 3 :=
  inst3 P (inst2 r (var 0) (var 2)) (var 1) (sndT (var 2))

def operator (r : PTm 2) (θ : PTm 1) : PTm 2 :=
  let M := target (var 1)
  select (lift r) M M (pairT (block θ (var 1)) (pairT (var 0) (var 1)))

def composes (r : PTm 2) (C g h u y : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift C) ⟶
    inst2 r (var 0) (pairT (Syn.shift h) (Syn.shift y)) ≐
    inst2 r (inst2 r (var 0) (pairT (Syn.shift g) (Syn.shift y)))
      (pairT (Syn.shift u) (Syn.shift y)))
ipra_subst composes [Syn.subst_shift,Syn.shift_subst]

theorem class_at (P : PTm 3) (r : PTm 2) (i j g y : PTm n) :
    Γ ⊢[PRAAx] inst3 (byClass P r) i j (pairT g y) ≐
      inst3 P (inst2 r i (pairT g y)) j y := by
  change Γ ⊢[PRAAx] Syn.subst ![i,j,pairT g y] (byClass P r) ≐ _
  simp only [byClass,subst_inst3,subst_inst2,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  exact congrInst3 P (.eqRefl _) (.eqRefl _) (snd_pair _ _)

theorem operator_at (r : PTm 2) (θ : PTm 1) (M K g y : PTm n)
    (hk : Γ ⊢[PRAAx] block θ y ≐ K) (hm : Γ ⊢[PRAAx] target y ≐ M) :
    Γ ⊢[PRAAx] inst2 (operator r θ) g y ≐ select (lift r) M M (pairT K (pairT g y)) := by
  change Γ ⊢[PRAAx] Syn.subst ![g,y] (operator r θ) ≐ _
  simp only [operator,subst_select,subst_target,subst_block,subst_pairT,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_rw [hm,hk] using [subst_select]

theorem compose_at (r : PTm 2) (K C t g h u y : PTm n)
    (hk : Γ ⊢[PRAAx] le one K) (ht : Γ ⊢[PRAAx] lt t (K*C))
    (e : Γ ⊢[PRAAx] composes r C g h u y) :
    let i := inst2 (lift r) t (pairT K (pairT g y))
    Γ ⊢[PRAAx] inst2 r (quo t K) (pairT h y) ≐ inst2 r (quo i K) (pairT u y) := by
  dsimp only
  refine Prf.eqTrans ?_ (congrInst2 r (coordinates r K (pairT g y) t hk).andE₁.eqSymm (.eqRefl _))
  have q := Division.quo_lt_of_lt_mul (Common.pos_of_one_le hk) ht
  ipra_elim e at (quo t K) with [q] using [composes,subst_inst2]

#print axioms class_at
#print axioms operator_at
#print axioms compose_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPacketAction
