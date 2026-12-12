import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadPositiveGram
import IPRADerivations.Foundations.BoundedInductTactic

/-! Expand the column scalar products after subtracting two
families of signed vectors. The integer scale can be any object
term, in particular an upper bound for a square root. -/

set_option autoImplicit false
set_option maxHeartbeats 330000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPositiveGram

open_ipra
open FiniteGramEnergy (entry)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def changeCell (A B : ZB3) : ZT 3 :=
  let r := fstT (var 2)
  let x := sndT (var 2)
  ZT.ofNat r * entry A (var 0) (var 1) x - entry B (var 0) (var 1) x

def difference (A B : ZB3) : ZB3 := ⟨(changeCell A B).pos,(changeCell A B).neg⟩

theorem difference_at (A B : ZB3) (i g r x : PTm n) :
    ZT.toZ Γ (entry (difference A B) i g (pairT r x)) =
      Groth.ι (Q.mk Γ r)*ZT.toZ Γ (entry A i g x) - ZT.toZ Γ (entry B i g x) := by
  change ZT.toZ Γ ((changeCell A B).subst ![i,g,pairT r x]) = _
  simp only [changeCell,ZT.subst_sub,ZT.subst_mul,ZT.subst_ofNat,subst_entry,subst_fstT,subst_sndT,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]
  rw [ZT.toZ_sub,ZT.toZ_mul,ZT.toZ_ofNat,natEq (fst_pair r x),
    entry_congr A (.eqRefl i) (.eqRefl g) (snd_pair r x),
    entry_congr B (.eqRefl i) (.eqRefl g) (snd_pair r x)]

theorem dot_zero (A B : ZB3) (g h x y : PTm n) : ZT.toZ Γ (dot A B zero g h x y) = 0 :=
  ZB.toZ_sum_zero _ _

theorem dot_succ (A B : ZB3) (N g h x y : PTm n) :
    ZT.toZ Γ (dot A B (succ N) g h x y) =
      ZT.toZ Γ (dot A B N g h x y)+ZT.toZ Γ (entry A N g x)*ZT.toZ Γ (entry B N h y) := by
  unfold dot
  rw [ZB.toZ_sum_succ,products_at]

def expansion (A B : ZB3) (N g h r x : PTm n) :=
  ZT.ofNat (r*r)*dot A A N g h x x + dot B B N g h x x -
    ZT.ofNat r*(dot A B N g h x x + dot B A N g h x x)

theorem subst_expansion {m : ℕ} (σ : Fin n → PTm m) (A B : ZB3) (N g h r x : PTm n) :
    (expansion A B N g h r x).subst σ =
      expansion A B (Syn.subst σ N) (Syn.subst σ g) (Syn.subst σ h) (Syn.subst σ r) (Syn.subst σ x) := by
  simp only [expansion,ZT.subst_mul,ZT.subst_sub,ZT.subst_add,ZT.subst_ofNat,PTm.subst_mul,subst_dot]

private theorem advance (A B : ZB3) (N g h r x : PTm n)
    (ih : Γ ⊢[PRAAx] ZT.eq (dot (difference A B) (difference A B) N g h (pairT r x) (pairT r x))
      (expansion A B N g h r x)) :
    Γ ⊢[PRAAx] ZT.eq (dot (difference A B) (difference A B) (succ N) g h (pairT r x) (pairT r x))
      (expansion A B (succ N) g h r x) := by
  apply ZT.derive
  rw [dot_succ,ZT.toZ_eq ih,difference_at,difference_at]
  simp only [expansion,ZT.toZ_sub,ZT.toZ_add,ZT.toZ_mul,ZT.toZ_ofNat,Q.mk_mul,map_mul,dot_succ]
  ring

theorem difference_dot (A B : ZB3) (N g h r x : PTm n) :
    Γ ⊢[PRAAx] ZT.eq (dot (difference A B) (difference A B) N g h (pairT r x) (pairT r x))
      (expansion A B N g h r x) := by
  ipra_binduct_upto N using [ZT.subst_eq,subst_expansion,subst_dot]
  · apply ZT.derive
    simp only [expansion,ZT.toZ_sub,ZT.toZ_add,ZT.toZ_mul,dot_zero]
    ring
  · ipra_step [ih,_hi] using [ZT.subst_eq,subst_expansion,subst_dot]
    exact advance A B _ _ _ _ _ ih

#print axioms difference_dot

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPositiveGram
