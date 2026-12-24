import IPRADerivations.Analysis.LinearAlgebra.Local.RationalBinaryIdealProduct
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalFilterIntegral

/-! # Ideal inclusions under a separability filter

Fix one source column during induction. Integrality of every prefix
leaves only the quantifier-free target membership test to induct on. -/

set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 1400000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Foundations.GeneratedModels.TermHull (bounded_induction BoundedTest)
open RationalBlockTriangular (zeroMat matMul_zero_left matAdd_congr_matEq)
open RationalCosetCode (latticeMem subst_latticeMem)
open RationalCyclicProduct (filtered subst_filtered filtered_prefix_integer filtered_zero filtered_succ)
open RationalIntegralBlocks (integerRect integer_mul integer_zero)
open RationalLatticeBox (integer_column)
open RationalMatrixAlgebra
open RationalMatrixDistributivity (matMul_add_left)

def MapsIdeal (M : PRAModel) (x : M.V) (L R d P : PTm 1) : Prop :=
  ∀ {X}, InIdeal M x L d X → InIdeal M x R d (matMul P X d d one)

variable {M : PRAModel} {x : M.V} {E e d D L R A B m P : PTm 1}

theorem maps_from_zero (F : PTm 1 → PTm 1) (f : PTm 2) (N : PTm 1)
    (ord : orderData E e d D ∈ theory M x) (dst : fullIdeal E R d ∈ theory M x)
    (read : ∀ i, Syn.subst (Syn.inst i) f = F i)
    (start : (F zero ≐ zeroMat d d) ∈ theory M x)
    (integral : ∀ i, le i N ∈ theory M x → integerRect (F i) d d ∈ theory M x)
    (step : ∀ i, lt i N ∈ theory M x → ∀ {X}, InIdeal M x L d X →
      InIdeal M x R d (matMul (F i) X d d one) →
      integerRect (matMul (F (succ i)) X d d one) d one ∈ theory M x →
      InIdeal M x R d (matMul (F (succ i)) X d d one)) :
    MapsIdeal M x L R d (F N) := by
  intro X z
  have image (i : PTm 1) (hi : le i N ∈ theory M x) :=
    ipra_fact [fi := integral i hi,ix := z.integral] => integer_mul fi ix
  let φ := latticeMem (Syn.shift R) (Syn.shift d)
    (matMul f (Syn.shift X) (Syn.shift d) (Syn.shift d) one)
  refine ⟨image N (by ipra_derive []; exact le_refl _),?_⟩
  refine bounded_induction (M := M) (x := x)
    (P := fun i => latticeMem R d (matMul (F i) X d d one) ∈ theory M x)
    N (BoundedTest.qf (φ := φ) trivial) ?_ ?_ ?_
  · intro i
    simp only [φ,subst_latticeMem,subst_matMul,InductTactics.subst_one,Syn.subst_inst_shift,read]
  · have z0 : InIdeal M x R d (zeroMat d one) :=
      ⟨by ipra_derive []; exact integer_zero _ _,by ipra_derive []; exact .eqRefl _⟩
    refine (z0.congr ord dst (image zero (by ipra_derive []; exact zero_le _)) ?_).member
    ipra_derive [start]
    exact matEq_symm (matEq_trans (matMul_congr_left X d d one (matEq_of_eq start))
      (matMul_zero_left d d one X))
  · intro i hi ih
    exact (step i hi z ⟨image i (ipra_fact [hi] => le_of_lt hi),ih⟩ (image (succ i) hi)).member

theorem filtered_maps (ord : orderData E e d D ∈ theory M x)
    (src : fullIdeal E L d ∈ theory M x) (dst : fullIdeal E R d ∈ theory M x)
    (ia : integerRect A d m ∈ theory M x) (ib : integerRect B d m ∈ theory M x)
    (ip : integerRect P d d ∈ theory M x) (map : MapsIdeal M x L R d P) :
    MapsIdeal M x L R d (filtered E d A B P m) := by
  refine maps_from_zero (filtered E d A B P)
    (filtered (Syn.shift E) (Syn.shift d) (Syn.shift A) (Syn.shift B) (Syn.shift P) (var 0))
    m ord dst ?_ ?_ ?_ ?_
  · intro i
    simp only [subst_filtered,Syn.subst_inst_shift,Syn.subst_var,Syn.inst_zero]
  · ipra_derive []
    exact filtered_zero _ _ _ _ _
  · intro i hi
    exact ipra_fact [ord,ia,ib,ip,hi] => filtered_prefix_integer ord.andE₂.andE₁ ia ib ip hi
  · intro i hi X z ih iy
    have left := ipra_fact [ia,hi] => integer_column ia hi
    have right := ipra_fact [ib,hi] => integer_column ib hi
    have term := (map (z.left ord src right)).left ord dst left
    refine (ih.add ord dst term).congr ord dst iy ?_
    ipra_derive []
    refine matEq_symm (matEq_trans
      (matMul_congr_left X d d one (matEq_of_eq (filtered_succ E d A B P i))) ?_)
    refine matEq_trans (matMul_add_left _ _ _ _ _ _) (matAdd_congr_matEq (matEq_refl _ _ _) ?_)
    exact matEq_trans (matMul_assoc _ _ _ d d d one)
      (matMul_congr_right _ d d one (matMul_assoc _ _ _ d d d one))

#print axioms maps_from_zero
#print axioms filtered_maps

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
