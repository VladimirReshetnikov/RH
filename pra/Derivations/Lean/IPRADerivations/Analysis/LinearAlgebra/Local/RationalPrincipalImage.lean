import IPRADerivations.Analysis.LinearAlgebra.Local.RationalBinaryIdealProduct
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLatticeChain
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLatticeFactorTest
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixProducts

/-! # Images of ideals under a nonzero integral multiplier

The original action coordinates still work on the image, since the
multiplier commutes with every basis action. Lattice coordinates for
the regular matrix give an explicit preimage of any member. -/

set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 1400000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory mem_and_iff)
open RationalCosetCode (chain_full chain_member member_of_chain latticeCoords
  product_of_code_zero columns_of_factor subst_columnsIn)
open RationalIntegralBlocks (integerRect subst_integerRect integer_regular integer_mul)
open RationalMatrixAlgebra
open RationalNegacyclic (integer_standard)
open RationalOrthogonalBasis (vecZero subst_vecZero)
open RationalStarAlgebraTraceForm (regRep regRep_comm algMul stdCol)

theorem multiplied_full {n : ℕ} {Γ : List (Fm PTm n)} {E e d D L u : PTm n}
    (ord : Γ ⊢[PRAAx] orderData E e d D) (a : Γ ⊢[PRAAx] fullIdeal E L d)
    (iu : Γ ⊢[PRAAx] integerRect u d one) (lu : Γ ⊢[PRAAx] neg (vecZero u d)) :
    Γ ⊢[PRAAx] fullIdeal E (multiplied E L d u) d := by
  have g := chain_full (integer_regular ord.andE₂.andE₁ iu) (norm_nonzero ord.andE₁ lu)
    a.andE₁ a.andE₂.andE₁
  refine .andI g.andE₁ (.andI g.andE₂ ?_)
  unfold stableLattice
  ipra_enter [hj] with [ord,a,iu,lu] using [subst_orderData,subst_fullIdeal,subst_integerRect,
    subst_vecZero,subst_columnsIn,subst_matMul,subst_basisAction,subst_multiplied]
  ipra_scope j _ _ shifting [E,e,d,L,u]
  have base := ord.andE₂.andE₁
  have img := chain_full (integer_regular base iu) (norm_nonzero ord.andE₁ lu)
    a.andE₁ a.andE₂.andE₁
  have h := stable_factor base a.andE₁ a.andE₂.andE₁ a.andE₂.andE₂ hj
  refine columns_of_factor img.andE₁ img.andE₂ ord.andE₂.andE₂.andE₂.andE₂
    (integer_mul (integer_regular base (integer_standard hj)) img.andE₁) h.andE₁ ?_
  exact ipra_chain matEq_trans [matMul_replace_right (regRep E' d' u') d' h.andE₂,
    matMul_replace_left L' d' (regRep_comm E' e' d' u' (stdCol d' j) ord.andE₁.andE₁),
    matMul_assoc _ _ _ _ _ _ _]

variable {M : PRAModel} {x : M.V} {E e d D L u X Y : PTm 1}

theorem in_multiplied_iff (ord : orderData E e d D ∈ theory M x)
    (a : fullIdeal E L d ∈ theory M x) (iu : integerRect u d one ∈ theory M x)
    (lu : neg (vecZero u d) ∈ theory M x) :
    InIdeal M x (multiplied E L d u) d Y ↔ integerRect Y d one ∈ theory M x ∧
      ∃ X, InIdeal M x L d X ∧ matEq Y (algMul E d u X) d one ∈ theory M x := by
  have ir := ipra_fact [ord,iu] => integer_regular ord.andE₂.andE₁ iu
  have pr := ipra_fact [ord,lu] => norm_nonzero ord.andE₁ lu
  have hd := ipra_fact [ord] => ord.andE₂.andE₂.andE₂.andE₂
  constructor
  · intro y
    have z := ipra_fact [ir,pr,a,hd,iy := y.integral,my := y.member] =>
      chain_member ir pr a.andE₁ a.andE₂.andE₁ hd iy my
    obtain ⟨my,mx⟩ := mem_and_iff.mp z
    have w := ipra_fact [ir,pr,iy := y.integral,my] => product_of_code_zero ir pr iy my
    obtain ⟨ix,eq⟩ := mem_and_iff.mp w
    exact ⟨y.integral,latticeCoords (regRep E d u) d Y,⟨ix,mx⟩,eq⟩
  · rintro ⟨iy,X,z,eq⟩
    exact ⟨iy,ipra_fact [ir,pr,a,hd,iy,ix := z.integral,mx := z.member,eq] =>
      member_of_chain ir pr a.andE₁ a.andE₂.andE₁ hd iy ix mx eq⟩

theorem InIdeal.multiplied (h : InIdeal M x L d X) (ord : orderData E e d D ∈ theory M x)
    (a : fullIdeal E L d ∈ theory M x) (iu : integerRect u d one ∈ theory M x)
    (lu : neg (vecZero u d) ∈ theory M x) :
    InIdeal M x (multiplied E L d u) d (algMul E d u X) :=
  (in_multiplied_iff ord a iu lu).mpr ⟨(h.left ord a iu).integral,X,h,
    by ipra_derive []; exact matEq_refl _ _ _⟩

#print axioms multiplied_full
#print axioms in_multiplied_iff
#print axioms InIdeal.multiplied

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
