import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborLeast

/-! Compact the least representatives to a consecutive list.
Every original candidate has an explicit class index and an
isometry from the representative at that index. -/

set_option autoImplicit false
set_option maxHeartbeats 330000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborRankWeights.Program

open_ipra
open LeanProofs.IPRA.Foundations.FilteredEnumeration (rank sel eqK equalizer_incl equalizer_unique
  equalizer_factor)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def lead (A : Program) : PTm 2 := A.first (var 1) (var 0)
def classesAt (A : Program) (x : PTm n) := rank (eqK A.lead (var 0)) (inst1 A.counts x) x
def reprAt (A : Program) (s x : PTm n) := sel (eqK A.lead (var 0)) s (inst1 A.counts x) x
def indexAt (A : Program) (t x : PTm n) := rank (eqK A.lead (var 0)) (A.first x t) x

ipra_subst classesAt [rank,subst_inst1]
ipra_subst reprAt [sel,Foundations.BoundedReflection.wit,subst_inst1]
ipra_subst indexAt [rank,subst_first]

variable {A : Program} {x s t : PTm n}

theorem lead_at (A : Program) (s x : PTm n) : inst2 A.lead s x = A.first x s := by
  ipra_eval [lead,subst_first]

theorem kept (hs : Γ ⊢[PRAAx] lt s (A.classesAt x)) :
    Γ ⊢[PRAAx] lt (A.reprAt s x) (inst1 A.counts x) ⋏ A.first x (A.reprAt s x) ≐ A.reprAt s x := by
  have a := equalizer_incl A.lead (var 0) hs
  rw [lead_at] at a
  simpa only [reprAt,inst2,Syn.subst_var,Matrix.cons_val_zero] using a

theorem represented (h : Γ ⊢[PRAAx] A.level x) (ht : Γ ⊢[PRAAx] lt t (inst1 A.counts x)) :
    let r := A.indexAt t x
    Γ ⊢[PRAAx] lt r (A.classesAt x) ⋏ A.related x (A.reprAt r x) t := by
  intro r
  have a := least ht (refl h ht)
  have e : Γ ⊢[PRAAx] inst2 A.lead (A.first x t) x ≐ inst2 (var 0) (A.first x t) x := by
    rw [lead_at]
    simpa only [inst2,Syn.subst_var,Matrix.cons_val_zero] using invariant h a.andE₁ ht a.andE₂.andE₁
  have b := equalizer_factor A.lead (var 0) a.andE₁ e
  refine .andI b.andE₁ ?_
  have q : Γ ⊢[PRAAx] A.reprAt r x ≐ A.first x t := b.andE₂
  ipra_rw [q] using [subst_related]
  exact a.andE₂.andE₁

theorem unique (h : Γ ⊢[PRAAx] A.level x) (hs : Γ ⊢[PRAAx] lt s (A.classesAt x))
    (ht : Γ ⊢[PRAAx] lt t (A.classesAt x))
    (a : Γ ⊢[PRAAx] A.related x (A.reprAt s x) (A.reprAt t x)) :
    Γ ⊢[PRAAx] s ≐ t := by
  have u := kept hs
  have v := kept ht
  have e := u.andE₂.eqSymm.eqTrans ((invariant h u.andE₁ v.andE₁ a).eqTrans v.andE₂)
  exact (equalizer_unique A.lead (var 0) hs e).eqTrans
    (equalizer_unique A.lead (var 0) ht (.eqRefl _)).eqSymm

theorem classification (h : Γ ⊢[PRAAx] A.level x) (hs : Γ ⊢[PRAAx] lt s (inst1 A.counts x))
    (ht : Γ ⊢[PRAAx] lt t (inst1 A.counts x)) :
    Γ ⊢[PRAAx] (A.related x s t ⟶ A.indexAt s x ≐ A.indexAt t x) ⋏
      (A.indexAt s x ≐ A.indexAt t x ⟶ A.related x s t) := by
  refine .andI (.impI ?_) (.impI ?_)
  · exact congrAp2 _ (invariant h.wk hs.wk ht.wk Prf.hyp0) (.eqRefl _)
  · have a := represented h hs
    have b := represented h ht
    have r := join h ht (kept b.andE₁).andE₁ (refl h ht) b.andE₂
    have u := join (Γ := (A.indexAt s x ≐ A.indexAt t x) :: Γ) h.wk hs.wk (kept a.andE₁).andE₁.wk (refl h hs).wk a.andE₂.wk
    have e : (A.indexAt s x ≐ A.indexAt t x) :: Γ ⊢[PRAAx] A.indexAt s x ≐ A.indexAt t x := Prf.hyp0
    ipra_rw [e] at u using [subst_related,subst_reprAt]
    exact join h.wk hs.wk ht.wk u r.wk

#print axioms represented
#print axioms unique
#print axioms classification

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborRankWeights.Program
