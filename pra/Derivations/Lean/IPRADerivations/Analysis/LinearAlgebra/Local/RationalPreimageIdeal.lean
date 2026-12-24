import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPreimageCoordinates
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIdealUnitAction
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalBasisTransportIntegral
import IPRADerivations.Foundations.GeneratedModels.TermInduction

/-! # Pull a full ideal back along a rectangular algebra action -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1400000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory mem_and_iff)
open LeanProofs.IPRA.Foundations.GeneratedModels.TermHull (bounded_test_iff)
open RationalCosetCode (columnsIn subst_columnsIn columns_of_factor)
open RationalIntegralAdjugate (weight)
open RationalIntegralBlocks (integerRect integer_mul integer_regular)
open RationalLatticePreimage (basis quotient recover)
open RationalMatrixAlgebra
open RationalNegacyclic (integer_standard)
open RationalStarAlgebraTraceForm (stdCol)

theorem preimage_action {n : ℕ} {Γ : List (Fm PTm n)} {V B d h R T U : PTm n}
    (iv : Γ ⊢[PRAAx] integerRect V d h)
    (ib : Γ ⊢[PRAAx] integerRect B d d) (pb : Γ ⊢[PRAAx] le one (weight B d))
    (hh : Γ ⊢[PRAAx] le one h) (ir : Γ ⊢[PRAAx] integerRect R h h)
    (it : Γ ⊢[PRAAx] integerRect T d d)
    (law : Γ ⊢[PRAAx] matEq (matMul U V d d h) (matMul V R d h h) d h)
    (act : Γ ⊢[PRAAx] matEq (matMul B T d d d) (matMul U B d d d) d d) :
    let K := basis B V d h
    Γ ⊢[PRAAx] columnsIn K (matMul R K h h h) h h := by
  intro K
  let Q := quotient B V d h
  ipra_rcases RationalLatticePreimage.spec iv ib pb as ⟨ik,pk,iq,vk,_,_⟩
  have eq : Γ ⊢[PRAAx] matEq (matMul V (matMul R K h h h) d h h)
      (matMul B (matMul T Q d d h) d d h) d h :=
    ipra_chain matEq_trans [matMul_replace_left K h (matEq_symm law),
      matMul_replace_right U d vk,matMul_replace_left Q h (matEq_symm act),
      matMul_assoc B T Q d d d h]
  have c := recover (integer_mul ir ik) (integer_mul it iq) eq pb
  exact columns_of_factor ik pk hh (integer_mul ir ik) c.andE₁ c.andE₂.andE₁

theorem preimage_ideal {M : PRAModel} {x : M.V} {p q : OrderProgram} {V B : PTm 1}
    (op : orderData p.E p.e p.d p.D ∈ theory M x) (oq : orderData q.E q.e q.d q.D ∈ theory M x)
    (b : fullIdeal p.E B p.d ∈ theory M x) (iv : integerRect V p.d q.d ∈ theory M x)
    (law : ∀ Y, preservesAction q p V Y ∈ theory M x) :
    fullIdeal q.E (basis B V p.d q.d) q.d ∈ theory M x := by
  have t := ipra_fact [iv,b] => RationalLatticePreimage.spec iv b.andE₁ b.andE₂.andE₁
  obtain ⟨ik,t⟩ := mem_and_iff.mp t
  refine mem_and_iff.mpr ⟨ik,mem_and_iff.mpr ⟨(mem_and_iff.mp t).1,?_⟩⟩
  rw [stableLattice,bounded_test_iff M x]
  case q => exact .all _ (.qf trivial)
  simp only [subst_columnsIn,subst_matMul,subst_basisAction,Syn.subst_var,Syn.inst_zero,
    Syn.subst_inst_shift]
  intro j hj
  ipra_derive [op,oq,b,iv,hj,eq := law (stdCol q.d j)]
  have is' := integer_standard hj
  have ac := ideal_action op.andE₁.andE₁ op.andE₂.andE₁ b.andE₁ b.andE₂.andE₁
    op.andE₂.andE₂.andE₂.andE₂ b.andE₂.andE₂ (integer_mul iv is')
  exact preimage_action iv b.andE₁ b.andE₂.andE₁ oq.andE₂.andE₂.andE₂.andE₂
    (integer_regular oq.andE₂.andE₁ is') ac.andE₁ eq ac.andE₂

#print axioms preimage_action
#print axioms preimage_ideal

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
