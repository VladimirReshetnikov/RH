import IPRADerivations.Algebra.FiniteAlgebra.TranslationBoxPrograms
import IPRADerivations.Foundations.GeneratedModels.ImageBoxCounting

/-! # Packing disjoint translates in the kernel of a table endomorphism -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1350000

namespace LeanProofs.IPRA.Algebra.FiniteAlgebra.TranslationTable

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels
open LeanProofs.IPRA.Foundations.BoundedClasses (imageSize)

variable {M : PRAModel} {x : M.V} {p : TranslationTable} {F G U V : PTm 2}
variable {a b i j k r s u v w : PTm 1}

/-- The rows of U lie in the kernel of G. Distinct rows remain
distinct under arbitrary translations from the image of F. -/
structure Packing (M : PRAModel) (x : M.V) (p : TranslationTable)
    (F G U : PTm 2) (a : PTm 1) : Prop where
  into : ∀ {k}, lt k a ∈ theory M x → lt (read U k) p.size ∈ theory M x
  kernel : ∀ {k}, lt k a ∈ theory M x → (read G (read U k) ≐ p.e) ∈ theory M x
  separate : ∀ {k w i u}, lt k a ∈ theory M x → lt w a ∈ theory M x →
    lt i p.size ∈ theory M x → lt u p.size ∈ theory M x →
    (p.mul (read U k) (read F i) ≐ p.mul (read U w) (read F u)) ∈ theory M x →
    (k ≐ w) ∈ theory M x

private theorem pack_image (l : Laws M x p) (f : Hom M x p F) (g : Hom M x p G)
    (zero : ∀ {i}, lt i p.size ∈ theory M x → (read G (read F i) ≐ p.e) ∈ theory M x)
    (t : Packing M x p F G U a)
    (hi : lt i p.size ∈ theory M x) (hj : lt j p.size ∈ theory M x) (hk : lt k a ∈ theory M x) :
    (read G (p.mul (p.mul (read U k) (read F i)) j) ≐ read G j) ∈ theory M x := by
  have base := g.map (t.into hk) (f.into hi)
  have step := g.map (l.closed (t.into hk) (f.into hi)) hj
  ipra_derive [base,step,a := t.kernel hk,b := zero hi,c := l.left l.identity,d := l.left (g.into hj)]
  have h := base.eqTrans ((congrInst3 p.op a b (.eqRefl (var 0))).eqTrans c)
  exact step.eqTrans ((congrInst3 p.op h (.eqRefl _) (.eqRefl (var 0))).eqTrans d)

theorem Packing.bound (t : Packing M x p F G U a)
    (l : Laws M x p) (f : Hom M x p F) (g : Hom M x p G)
    (zero : ∀ {i}, lt i p.size ∈ theory M x → (read G (read F i) ≐ p.e) ∈ theory M x) :
    le ((imageSize F p.size (var 0) * imageSize G p.size (var 0)) * a) p.size ∈ theory M x := by
  refine image_box_injection (p.pack F U) ?_ ?_
  · intro i j k hi hj hk
    rw [pack_at]
    exact l.closed (l.closed (t.into hk) (f.into hi)) hj
  intro i j k u v w hi hj hk hu hv hw eq
  rw [pack_at,pack_at] at eq
  constructor
  · ipra_derive [a := pack_image l f g zero t hi hj hk,b := pack_image l f g zero t hu hv hw,eq]
    exact a.eqSymm.eqTrans ((congrInst2 G eq (.eqRefl (var 0))).eqTrans b)
  intro same
  have row := l.cancel (l.closed (t.into hk) (f.into hi)) (l.closed (t.into hw) (f.into hu)) hv
    (ipra_fact [same,eq] => (congrInst3 p.op (.eqRefl _) same (.eqRefl (var 0))).eqSymm.eqTrans eq)
  have kw := t.separate hk hw hi hu row
  refine ⟨l.cancel_left (f.into hi) (f.into hu) (t.into hw) ?_,kw⟩
  ipra_derive [row,kw]
  have same := congrInst2 U kw (.eqRefl (var 0))
  exact (congrInst3 p.op same (.eqRefl _) (.eqRefl (var 0))).eqSymm.eqTrans row

#print axioms Packing.bound

end LeanProofs.IPRA.Algebra.FiniteAlgebra.TranslationTable
