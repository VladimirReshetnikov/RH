import IPRADerivations.Analysis.LinearAlgebra.Local.RationalProjectorLabels

/-! # Multiplying two projector labels

The operation on readers is computed directly from the bounded
table's operation g and the unit label o. We need its value on the
two represented factors only. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.RationalBoundedInputs

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open RationalBlockRank (regular_comm)
open RationalMatrixAlgebra (matEq matMul)
open RationalResidueProjector

def readerOp (g : PTm 3) : PTm 3 :=
  let o := fstT (var 2 : PTm 3)
  let y := sndT (var 2 : PTm 3)
  inst3 g (inst3 g o (var 0) y) (inst3 g o (var 1) y) y

theorem readerOp_at {n : ℕ} {Γ : List (Fm PTm n)} (g : PTm 3) (i j o y : PTm n) :
    Γ ⊢[PRAAx] inst3 (readerOp g) i j (pairT o y) ≐
      inst3 g (inst3 g o i y) (inst3 g o j y) y := by
  ipra_eval! [readerOp,subst_inst3]

variable {M : PRAModel} {x : M.V} {q E e m C d y A D V : PTm 1}
variable {f : PTm 2} {g : PTm 3} {T : PTm 1 → PTm 1 → PTm 1 → Prop}

theorem PairLabels.reader_product (labels : PairLabels M x E e m C f g y T)
    (h : ReductionAt M x E e m C d) (hq : prime q ∈ theory M x) (large : lt C q ∈ theory M x)
    (a : ProjectorAt M x q E e m A) (b : ProjectorAt M x q E e m D)
    (v : ProjectorAt M x q E e m V)
    (sep : orthogonal q (complement A m) (complement D m) m ∈ theory M x)
    (eq : matEq (matMul A D m m m) V m m ∈ theory M x) :
    let o := inst2 f (store m C one e) y
    (reader f q E m C V y ≐ inst3 (readerOp g) (reader f q E m C A y)
      (reader f q E m C D y) (pairT o y)) ∈ theory M x := by
  intro o
  have comm : matEq (matMul D A m m m) (matMul A D m m m) m m ∈ theory M x := by
    ipra_derive [field := h.field,ra := a.reg,rd := b.reg]
    exact regular_comm field.andE₁ rd ra
  have mul : (reader f q E m C V y ≐ inst3 g (projectorLabel f q E m C A y)
      (projectorLabel f q E m C D y) y) ∈ theory M x := by
    refine labels.factor_product h hq (labels.projector_factor h hq large a)
      (labels.projector_factor h hq large b) (labels.reader_factor h hq large v) ?_ ?_
    · ipra_derive [hq,ia := a.integral,id := b.integral,iv := v.integral,pa := a.proj,
        pd := b.proj,pv := v.proj,sep,comm,eq]
      exact triple_weight hq ia id iv pa pd pv sep comm eq
    · ipra_derive [hq,ia := a.integral,id := b.integral,iv := v.integral,pv := v.proj,comm,eq]
      exact triple_divisible hq ia id iv pv comm eq
  ipra_derive [mul,left := labels.projector_label h hq large a,
    right := labels.projector_label h hq large b]
  exact mul.eqTrans ((congrInst3 g left right (.eqRefl y)).eqTrans (readerOp_at g _ _ o y).eqSymm)

#print axioms readerOp_at
#print axioms PairLabels.reader_product

end LeanProofs.IPRA.Analysis.RationalBoundedInputs
