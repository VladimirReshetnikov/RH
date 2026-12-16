import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadGramExchange
import IPRADerivations.Analysis.LinearAlgebra.DifferenceTensor.SpreadRamifiedUnit

/-! Signed scalar products of actual columns. The entrywise product
of two Gram matrices is again a Gram matrix, by taking the tensor
product of each pair of corresponding columns. -/

set_option autoImplicit false
set_option maxHeartbeats 330000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPositiveGram

open_ipra
open FiniteGramEnergy (entry gram gram_product_at)
open SpreadGramExchange (col col_entry col_sum)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem gram_dot (A : ZB3) (G L k x : PTm n) :
    ZT.toZ Γ ((gram A).cols.val k (pairT L (pairT G x))) =
      ZT.toZ Γ (dot A A L (quo k G) (rem k G) x x) := by
  rw [col_sum]
  apply ZB.toZ_sum_congr
  ipra_enter [hi] using [subst_data]
  apply ZT.derive
  rw [col_entry,products_at]
  have p := gram_product_at (Γ := lt (var 0) (Syn.shift L) :: Γ.map Fm.shift)
    A (var 0) (Syn.shift k) (Syn.shift G) (Syn.shift x)
  have e := congrArg₂ (· - ·) (natEq p.andE₁) (natEq p.andE₂)
  refine e.trans ?_
  change ZT.toZ _ (entry A _ _ _ * entry A _ _ _) = _
  rw [ZT.toZ_mul]
  exact _root_.mul_comm _ _

private def tensorCell (A B : ZB3) : ZT 3 :=
  let L := fstT (var 2)
  let x := fstT (sndT (var 2))
  let y := sndT (sndT (var 2))
  entry A (rem (var 0) L) (var 1) x * entry B (quo (var 0) L) (var 1) y

def tensor (A B : ZB3) : ZB3 := ⟨(tensorCell A B).pos,(tensorCell A B).neg⟩

theorem tensor_at (A B : ZB3) (i g L x y : PTm n) :
    ZT.toZ Γ (entry (tensor A B) i g (pairT L (pairT x y))) =
      ZT.toZ Γ (entry A (rem i L) g x)*ZT.toZ Γ (entry B (quo i L) g y) := by
  change ZT.toZ Γ ((tensorCell A B).subst ![i,g,pairT L (pairT x y)]) = _
  simp only [tensorCell,ZT.subst_mul,subst_entry,subst_ap2,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]
  have a := fst_pair (Γ := Γ) L (pairT x y)
  have b := snd_pair (Γ := Γ) L (pairT x y)
  rw [ZT.toZ_mul]
  exact congrArg₂ (· * ·) (entry_congr A (congrAp2 remF (.eqRefl _) a) (.eqRefl _) b.fstE)
    (entry_congr B (congrAp2 quoF (.eqRefl _) a) (.eqRefl _) b.sndE)

#print axioms gram_dot
#print axioms tensor_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPositiveGram
