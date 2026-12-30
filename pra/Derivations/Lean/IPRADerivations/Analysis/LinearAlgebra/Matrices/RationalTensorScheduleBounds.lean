import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTensorEvaluations

/-! # Local norm estimates before choosing representatives

Bound each map after its first input is fixed. This tests only
the small rectangular block at a list position. No estimate is
needed on the entire real tensor product. -/

set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.RationalTensorSchedule

open_ipra

open RationalClassSchedule (caps)
open RationalMatrixAlgebra
open RationalMatrixScaling (scaleMat subst_scaleMat)
open RationalMatrixTraceAndProjectors (metricGram subst_metricGram)
open RationalPositiveDefiniteEquivalence (loewnerLe subst_loewnerLe)
open RationalTensorColumn (insert subst_insert)

variable {n : ℕ} {Γ : List (Fm PTm n)} {o J A X : PTm 2}
  {N t m r b z y G H g a : PTm n}

def sizeTest (o J A X : PTm 2) (t m r b z y G H g a : PTm n) :=
  le (inst2 o (inst2 J t y) z) g ⋏
  loewnerLe (metricGram G (matMul (inst2 A t y) (insert (inst2 X t y) r b) m (r*b) b) m b)
    (scaleMat a H b b) b

ipra_subst sizeTest [subst_inst2,subst_loewnerLe,subst_metricGram,subst_matMul,
  subst_insert,subst_scaleMat,PTm.subst_mul]

def sizes (o J A X : PTm 2) (N m r b z y G H g a : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶ sizeTest o J A X (var 0) (Syn.shift m) (Syn.shift r)
    (Syn.shift b) (Syn.shift z) (Syn.shift y) (Syn.shift G) (Syn.shift H)
    (Syn.shift g) (Syn.shift a))

ipra_subst sizes [Syn.subst_shift,Syn.shift_subst,subst_sizeTest]

theorem size_at (c p d u : PTm n)
    (h : Γ ⊢[PRAAx] sizeTest o J A X t m r b z y G H g a) :
    let v := input m r b c p d u y
    Γ ⊢[PRAAx] le (inst2 o (inst2 (raw J) t v) z) g ⋏
      loewnerLe (metricGram G (inst2 (fixedMap A X) t v) m b) (scaleMat a H b b) b := by
  intro v
  unfold v
  ipra_rw [raw_at J t m r b c p d u y,fixed_at A X t m r b c p d u y]
    using [subst_inst2,subst_loewnerLe,subst_metricGram]
  exact h

theorem caps_input (c p d u : PTm n)
    (h : Γ ⊢[PRAAx] sizes o J A X N m r b z y G H g a) :
    Γ ⊢[PRAAx] caps o (raw J) (fixedMap A X) N m b z (input m r b c p d u y) G H g a := by
  unfold caps
  ipra_enter [ht] using
    [subst_inst2,subst_loewnerLe,subst_metricGram,subst_scaleMat,subst_input]
  exact size_at _ _ _ _ (h.allOpen.wk.impE ht)

#print axioms size_at
#print axioms caps_input

end LeanProofs.IPRA.Analysis.RationalTensorSchedule
