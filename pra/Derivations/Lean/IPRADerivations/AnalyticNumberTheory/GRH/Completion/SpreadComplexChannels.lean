import IPRADerivations.Foundations.GuardedTotalization
import IPRADerivations.Analysis.LinearAlgebra.Gram.SpreadPositiveDifference
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadPositiveGram

/-! Interleave real and imaginary coordinates into a single integer
column. Its dot product is the sum of the two channel products. -/

set_option autoImplicit false
set_option maxHeartbeats 360000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPositiveGram

open_ipra
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel sel_zero sel_one)
open FiniteGramEnergy (entry)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def select (a b : PTm 3) : PTm 3 :=
  sel (rem (var 0) two)
    (inst3 b (quo (var 0) two) (var 1) (var 2))
    (inst3 a (quo (var 0) two) (var 1) (var 2))

def interleave (A B : ZB3) : ZB3 := ⟨select A.pos B.pos,select A.neg B.neg⟩

private theorem choose (a b : PTm 3) (j g x : PTm n) :
    inst3 (select a b) j g x =
      sel (rem j two) (inst3 b (quo j two) g x) (inst3 a (quo j two) g x) := by
  change Syn.subst ![j,g,x] (select a b) = _
  simp [select,sel,subst_inst3]

private theorem even (a b : PTm 3) (i g x : PTm n) :
    Γ ⊢[PRAAx] inst3 (select a b) (i+i) g x ≐ inst3 a i g x := by
  have qr := BlockSum.qr_block (Γ := Γ) (i := i) Common.two_pos
    (by ipra_le! : Γ ⊢[PRAAx] lt zero two)
  rw [choose]
  have e : Γ ⊢[PRAAx] i+i ≐ i*two+zero := by ipra_ring
  refine (sel_zero ((congrAp2 remF e (.eqRefl _)).eqTrans qr.andE₂)).eqTrans ?_
  exact congrInst3 _ ((congrAp2 quoF e (.eqRefl _)).eqTrans qr.andE₁) (.eqRefl _) (.eqRefl _)

private theorem odd (a b : PTm 3) (i g x : PTm n) :
    Γ ⊢[PRAAx] inst3 (select a b) (succ (i+i)) g x ≐ inst3 b i g x := by
  have qr := BlockSum.qr_block (Γ := Γ) (i := i) Common.two_pos
    (by ipra_le! : Γ ⊢[PRAAx] lt one two)
  rw [choose]
  have e : Γ ⊢[PRAAx] succ (i+i) ≐ i*two+one := by ipra_ring
  refine (sel_one ((congrAp2 remF e (.eqRefl _)).eqTrans qr.andE₂)).eqTrans ?_
  exact congrInst3 _ ((congrAp2 quoF e (.eqRefl _)).eqTrans qr.andE₁) (.eqRefl _) (.eqRefl _)

theorem real_at (A B : ZB3) (i g x : PTm n) :
    ZT.toZ Γ (entry (interleave A B) (i+i) g x) = ZT.toZ Γ (entry A i g x) :=
  congrArg₂ (· - ·) (natEq (even A.pos B.pos i g x)) (natEq (even A.neg B.neg i g x))

theorem imaginary_at (A B : ZB3) (i g x : PTm n) :
    ZT.toZ Γ (entry (interleave A B) (succ (i+i)) g x) = ZT.toZ Γ (entry B i g x) :=
  congrArg₂ (· - ·) (natEq (odd A.pos B.pos i g x)) (natEq (odd A.neg B.neg i g x))

private theorem advance_channels (A B : ZB3) (N g h x y : PTm n)
    (e : Γ ⊢[PRAAx] ZT.eq (dot (interleave A B) (interleave A B) (N+N) g h x y)
      (dot A A N g h x y + dot B B N g h x y)) :
    Γ ⊢[PRAAx] ZT.eq (dot (interleave A B) (interleave A B) (succ N+succ N) g h x y)
      (dot A A (succ N) g h x y + dot B B (succ N) g h x y) := by
  ipra_rw [show Γ ⊢[PRAAx] succ N+succ N ≐ succ (succ (N+N)) by ipra_ring]
    using [ZT.subst_eq,ZT.subst_add,subst_dot]
  apply ZT.derive
  rw [dot_succ,dot_succ,ZT.toZ_eq e,real_at,real_at,imaginary_at,imaginary_at,
    ZT.toZ_add,ZT.toZ_add,dot_succ,dot_succ]
  ring

theorem channels (A B : ZB3) (N g h x y : PTm n) :
    Γ ⊢[PRAAx] ZT.eq (dot (interleave A B) (interleave A B) (N+N) g h x y)
      (dot A A N g h x y + dot B B N g h x y) := by
  ipra_binduct_upto N using [ZT.subst_eq,ZT.subst_add,subst_dot]
  · ipra_rw [zero_add _] using [ZT.subst_eq,ZT.subst_add,subst_dot]
    apply ZT.derive
    rw [ZT.toZ_add,dot_zero,dot_zero,dot_zero,_root_.zero_add]
  · ipra_step [ih,_hi] using [ZT.subst_eq,ZT.subst_add,subst_dot]
    exact advance_channels A B _ _ _ _ _ ih

#print axioms channels

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPositiveGram
