import IPRADerivations.Foundations.GeneratedModels.RectangleCounting

/-! # Translation and endomorphism laws for multiplication tables -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1350000

namespace LeanProofs.IPRA.Algebra.FiniteAlgebra

open_ipra
/-- A multiplication program on an interval with distinguished identity. -/
structure TranslationTable where
  size : PTm 1
  e : PTm 1
  op : PTm 3

namespace TranslationTable

open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels

variable {M : PRAModel} {x : M.V} {p : TranslationTable} {F G U V : PTm 2}
variable {a b i j k r s u v w : PTm 1}

def mul (p : TranslationTable) (a b : PTm 1) := inst3 p.op a b (var 0)
def read (F : PTm 2) (a : PTm 1) := inst2 F a (var 0)

/-- The count only needs cancellation, an identity and division on the left. -/
structure Laws (M : PRAModel) (x : M.V) (p : TranslationTable) : Prop where
  identity : lt p.e p.size ∈ theory M x
  closed : ∀ {a b}, lt a p.size ∈ theory M x → lt b p.size ∈ theory M x →
    lt (p.mul a b) p.size ∈ theory M x
  left : ∀ {a}, lt a p.size ∈ theory M x → (p.mul p.e a ≐ a) ∈ theory M x
  right : ∀ {a}, lt a p.size ∈ theory M x → (p.mul a p.e ≐ a) ∈ theory M x
  cancel : ∀ {a b i}, lt a p.size ∈ theory M x → lt b p.size ∈ theory M x →
    lt i p.size ∈ theory M x → (p.mul a i ≐ p.mul b i) ∈ theory M x → (a ≐ b) ∈ theory M x
  cancel_left : ∀ {a b i}, lt a p.size ∈ theory M x → lt b p.size ∈ theory M x →
    lt i p.size ∈ theory M x → (p.mul i a ≐ p.mul i b) ∈ theory M x → (a ≐ b) ∈ theory M x
  divide : ∀ {a b}, lt a p.size ∈ theory M x → lt b p.size ∈ theory M x →
    ∃ i, lt i p.size ∈ theory M x ∧ (p.mul a i ≐ b) ∈ theory M x

structure Hom (M : PRAModel) (x : M.V) (p : TranslationTable) (F : PTm 2) : Prop where
  into : ∀ {a}, lt a p.size ∈ theory M x → lt (read F a) p.size ∈ theory M x
  map : ∀ {a b}, lt a p.size ∈ theory M x → lt b p.size ∈ theory M x →
    (read F (p.mul a b) ≐ p.mul (read F a) (read F b)) ∈ theory M x

theorem Laws.positive (l : Laws M x p) : le one p.size ∈ theory M x :=
  ipra_fact [he := l.identity] => le_trans (Common.one_le_succ _) he

theorem Laws.kernel_factor (l : Laws M x p) (f : Hom M x p F)
    (ha : lt a p.size ∈ theory M x) (hb : lt b p.size ∈ theory M x)
    (eq : (read F b ≐ read F a) ∈ theory M x) :
    ∃ i, lt i p.size ∈ theory M x ∧ (read F i ≐ p.e) ∈ theory M x ∧
      (p.mul a i ≐ b) ∈ theory M x := by
  obtain ⟨i,hi,e⟩ := l.divide ha hb
  refine ⟨i,hi,l.cancel_left (f.into hi) l.identity (f.into ha) ?_,e⟩
  ipra_derive [h := f.map ha hi,e,eq,t := l.right (f.into ha)]
  exact h.eqSymm.eqTrans ((congrInst2 F e (.eqRefl (var 0))).eqTrans (eq.eqTrans t.eqSymm))

#print axioms Laws.positive
#print axioms Laws.kernel_factor

end TranslationTable

end LeanProofs.IPRA.Algebra.FiniteAlgebra
