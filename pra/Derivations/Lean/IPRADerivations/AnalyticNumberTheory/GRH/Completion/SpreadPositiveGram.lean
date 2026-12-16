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

theorem subst_entry {m : ℕ} (σ : Fin n → PTm m) (A : ZB3) (i g x : PTm n) :
    (entry A i g x).subst σ = entry A (Syn.subst σ i) (Syn.subst σ g) (Syn.subst σ x) := by
  simp [entry,ZT.subst]

def data (g h x y : PTm n) := pairT (pairT g x) (pairT h y)

ipra_subst data

private def terms (A B : ZB3) : ZT 2 :=
  let a := fstT (var 1)
  let b := sndT (var 1)
  entry A (var 0) (fstT a) (sndT a) * entry B (var 0) (fstT b) (sndT b)

def products (A B : ZB3) : ZB := ⟨(terms A B).pos,(terms A B).neg⟩

def dot (A B : ZB3) (L g h x y : PTm n) := (products A B).sum L (data g h x y)

theorem subst_dot {m : ℕ} (σ : Fin n → PTm m) (A B : ZB3) (L g h x y : PTm n) :
    (dot A B L g h x y).subst σ =
      dot A B (Syn.subst σ L) (Syn.subst σ g) (Syn.subst σ h) (Syn.subst σ x) (Syn.subst σ y) := by
  simp [dot,ZT.subst,ZB.sum,subst_data]

theorem entry_congr (A : ZB3) {i j g h x y : PTm n} (hi : Γ ⊢[PRAAx] i ≐ j)
    (hg : Γ ⊢[PRAAx] g ≐ h) (hx : Γ ⊢[PRAAx] x ≐ y) :
    ZT.toZ Γ (entry A i g x) = ZT.toZ Γ (entry A j h y) :=
  congrArg₂ (· - ·) (natEq (congrInst3 A.pos hi hg hx)) (natEq (congrInst3 A.neg hi hg hx))

theorem products_at (A B : ZB3) (i g h x y : PTm n) :
    ZT.toZ Γ ((products A B).val i (data g h x y)) =
      ZT.toZ Γ (entry A i g x)*ZT.toZ Γ (entry B i h y) := by
  change ZT.toZ Γ ((terms A B).subst ![i,data g h x y]) = _
  simp only [terms,ZT.subst_mul,subst_entry,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  have a := fst_pair (Γ := Γ) (pairT g x) (pairT h y)
  have b := snd_pair (Γ := Γ) (pairT g x) (pairT h y)
  rw [ZT.toZ_mul]
  exact congrArg₂ (· * ·) (entry_congr A (.eqRefl _) a.fstE a.sndE)
    (entry_congr B (.eqRefl _) b.fstE b.sndE)

theorem flip (A B : ZB3) (L g h x y : PTm n) :
    ZT.toZ Γ (dot A B L g h x y) = ZT.toZ Γ (dot B A L h g y x) := by
  apply ZB.toZ_sum_congr
  ipra_enter [_hi] using [subst_data]
  apply ZT.derive
  rw [products_at,products_at]
  ring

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
