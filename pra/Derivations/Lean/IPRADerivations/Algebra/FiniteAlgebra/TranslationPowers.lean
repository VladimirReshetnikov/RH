import IPRADerivations.Core.Chain
import IPRADerivations.Algebra.FiniteAlgebra.TranslationImage
import IPRADerivations.Foundations.GeneratedModels.BoundedTermInduction

/-! # Powers in a finite group and their images under endomorphisms -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1350000

namespace LeanProofs.IPRA.Algebra.FiniteAlgebra.TranslationTable

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels
open LeanProofs.IPRA.Foundations.GeneratedModels.TermHull (bounded_induction BoundedTest)

variable {M : PRAModel} {x : M.V} {p : TranslationTable} {F G H J : PTm 2}
variable {a b i j k r s u v w B c n g t : PTm 1}

/-- A program for successive powers of g, including nonstandard indices. -/
structure Powers (M : PRAModel) (x : M.V) (p : TranslationTable) (J : PTm 2) (g : PTm 1) :
    Prop where
  into : ∀ i, lt (read J i) p.size ∈ theory M x
  start : (read J zero ≐ p.e) ∈ theory M x
  step : ∀ i, (read J (succ i) ≐ p.mul (read J i) g) ∈ theory M x

theorem Powers.add (h : Powers M x p J g) (l : Group M x p)
    (hg : lt g p.size ∈ theory M x) (i j : PTm 1) :
    (read J (i + j) ≐ p.mul (read J i) (read J j)) ∈ theory M x := by
  let y := Syn.shift (var 0 : PTm 1)
  let φ := inst2 J (Syn.shift i + var 0) y ≐
    inst3 p.op (Syn.shift (read J i)) (inst2 J (var 0) y) y
  refine bounded_induction (M := M) (x := x)
    (P := fun k => (read J (i + k) ≐ p.mul (read J i) (read J k)) ∈ theory M x)
    j (BoundedTest.qf (φ := φ) trivial) ?_ ?_ ?_
  · intro k
    simp only [φ,y,Fm.subst_eq,PTm.subst_add,subst_inst2,subst_inst3,Syn.subst_var,
      Syn.inst_zero,Syn.subst_inst_shift,TranslationTable.read,TranslationTable.mul]
  · ipra_derive [z := h.start,u := l.right (h.into i)]
    exact ipra_chain [congrInst2 J (add_zero i) (.eqRefl (var 0)),← u,
      congrInst3 p.op (.eqRefl _) z.eqSymm (.eqRefl (var 0))]
  · intro k _ ih
    ipra_derive [ih,e := h.step (i + k),r := h.step k,a := l.assoc (h.into i) (h.into k) hg]
    exact ipra_chain [congrInst2 J (add_succ i k) (.eqRefl (var 0)),e,
      congrInst3 p.op ih (.eqRefl g) (.eqRefl (var 0)),a,
      congrInst3 p.op (.eqRefl _) r.eqSymm (.eqRefl (var 0))]

theorem Powers.in_kernel (h : Powers M x p J g) (l : Group M x p) (f : Hom M x p G)
    (hg : lt g p.size ∈ theory M x) (fix : (read G g ≐ p.e) ∈ theory M x) (i : PTm 1) :
    (read G (read J i) ≐ p.e) ∈ theory M x := by
  let y := Syn.shift (var 0 : PTm 1)
  let φ := inst2 G (inst2 J (var 0) y) y ≐ Syn.shift p.e
  refine bounded_induction (M := M) (x := x)
    (P := fun k => (read G (read J k) ≐ p.e) ∈ theory M x)
    i (BoundedTest.qf (φ := φ) trivial) ?_ ?_ ?_
  · intro k
    simp only [φ,y,Fm.subst_eq,subst_inst2,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift,
      TranslationTable.read]
  · ipra_derive [e := h.start,u := f.identity l]
    exact (congrInst2 G e (.eqRefl (var 0))).eqTrans u
  · intro k _ ih
    ipra_derive [ih,fix,e := h.step k,t := f.map (h.into k) hg,u := l.left l.identity]
    exact ipra_chain [congrInst2 G e (.eqRefl (var 0)),t,
      congrInst3 p.op ih fix (.eqRefl (var 0)),u]

#print axioms Powers.add
#print axioms Powers.in_kernel

end LeanProofs.IPRA.Algebra.FiniteAlgebra.TranslationTable
