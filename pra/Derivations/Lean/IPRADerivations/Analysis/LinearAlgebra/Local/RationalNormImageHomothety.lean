import IPRADerivations.Analysis.LinearAlgebra.Local.RationalHomothetyByMembers
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalNormImage
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalHomothetyPreimage
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalZeroNorm

/-! # Relative norms preserve ideal class equality -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2250000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open RationalIntegralBlocks (integerRect)
open RationalMatrixAlgebra (matEq)
open RationalMatrixScaling (scaleMat)
open RationalSignedInteger (natCode)
open RationalStarAlgebraTraceForm (algMul)
open LeanProofs.IPRA.Foundations.GeneratedModels (mem_and_iff)
open RationalImageTransport (integer_scale)

variable {M : PRAModel} {x : M.V} {p q : OrderProgram} {ν : PTm 2} {n : PTm 1} {A B I J L X Y Z U m t s : PTm 1}
open RationalIntegralAdjugate (weight)
open RationalMatrixAlgebra (matEq_trans matEq_symm)
open RationalOrthogonalBasis (vecZero)

theorem RelativeNorm.live (h : RelativeNorm M x p q ν n)
    (ix : integerRect X p.d one ∈ theory M x) (lx : neg (vecZero X p.d) ∈ theory M x) :
    neg (vecZero (inst2 ν X (var 0)) q.d) ∈ theory M x := by
  ipra_derive [a := h.source,b := h.target,lx,iy := h.integral ix,eq := h.absolute ix]
  have pos := le_congr (.eqRefl one) eq.eqSymm (norm_nonzero a.andE₁ lx)
  exact .impI ((OrderTactics.ne_zero_of_one_le pos).wk.impE
    (norm_of_zero b.andE₂.andE₁.wk iy.wk b.andE₂.andE₂.andE₂.andE₂.wk Prf.hyp0))

private theorem scalar_action (ord : orderData q.E q.e q.d q.D ∈ theory M x) (r Z : PTm 1) :
    matEq (algMul q.E q.d (scaleMat (natCode r) q.e q.d one) Z)
      (scaleMat (natCode r) Z q.d one) q.d one ∈ theory M x := by
  ipra_derive [ord]
  have c := ord.andE₁.andE₁
  ipra_alg_expr c

theorem NormImage.class_eq (f : NormImage M x p q ν A I) (g : NormImage M x p q ν B J)
    (h : RelativeNorm M x p q ν n)
    (eq : (classIndex p.E p.e p.d p.D A ≐ classIndex p.E p.e p.d p.D B) ∈ theory M x) :
    (classIndex q.E q.e q.d q.D I ≐ classIndex q.E q.e q.d q.D J) ∈ theory M x := by
  have a := f.source
  have b := g.source
  have ord := h.source
  have hit := ipra_fact [ord,a,b,eq] => equivalent_of_classIndex ord a b eq
  have data := ipra_fact [ord,a,b,hit] => homothetyBit_spec ord.andE₂.andE₁
    ord.andE₂.andE₂.andE₂.andE₂ a.andE₁ a.andE₂.andE₁ b.andE₁ b.andE₂.andE₁ hit
  obtain ⟨iu,t⟩ := mem_and_iff.mp data
  obtain ⟨lu,t⟩ := mem_and_iff.mp t
  have span := (mem_and_iff.mp t).2
  have hb := ipra_fact [b] => b.andE₂.andE₁
  let r := pw (weight B p.d) n
  have hr := ipra_fact [hb] => pw_one_le hb n
  have is' := ipra_fact [d := h.target] => integer_scale r d.andE₂.andE₂.andE₁
  have iu' := h.integral iu
  refine class_of_member_maps h.target f.full g.full iu' (h.live iu lu) hr ?_ ?_
  · intro Z z
    obtain ⟨W,w,d⟩ := g.transfer f.full iu' is' (by
      intro Y y
      have t := ipra_fact [ord,a,b,iy := y.integral,my := y.member,span] =>
        move_member (b := weight B p.d) ord a b iy my span
      obtain ⟨iw,t⟩ := mem_and_iff.mp t
      obtain ⟨mw,d⟩ := mem_and_iff.mp t
      have link := h.link hb iu y.integral iw d
      refine ⟨_, f.image ⟨iw,mw⟩,?_⟩
      ipra_derive [link,base := h.target]
      have c := base.andE₁.andE₁
      ipra_alg_expr c with [link]
      linear_combination link) z
    exact ⟨W,w,ipra_fact [d,s := scalar_action h.target r W] => matEq_trans d s⟩
  · intro Z z
    obtain ⟨W,w,d⟩ := f.transfer g.full is' iu' (by
      intro Y y
      have t := ipra_fact [ord,a,b,iy := y.integral,my := y.member,span] =>
        preimage_member (b := weight B p.d) ord a b iy my span
      obtain ⟨iw,t⟩ := mem_and_iff.mp t
      obtain ⟨mw,d⟩ := mem_and_iff.mp t
      have link := h.link hb iu iw y.integral d
      refine ⟨_, g.image ⟨iw,mw⟩,?_⟩
      ipra_derive [link,base := h.target]
      have c := base.andE₁.andE₁
      ipra_alg_expr c with [link]
      linear_combination -link) z
    exact ⟨W,w,ipra_fact [d,s := scalar_action h.target r Z] => matEq_trans (matEq_symm d) s⟩

#print axioms RelativeNorm.live
#print axioms NormImage.class_eq

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
