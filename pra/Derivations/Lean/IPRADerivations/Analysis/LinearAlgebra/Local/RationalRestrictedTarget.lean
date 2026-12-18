import IPRADerivations.Analysis.LinearAlgebra.Local.RationalRestrictedColumns
import IPRADerivations.Core.LinearCombination

/-! # Local clearing operators on a target subspace

Both the source and target are given by arbitrary full-column matrices.
In saturated coordinates, restricting a map to the source and taking
coordinates in the target preserves its clearing cost. If the map is a
retraction and the target is contained in the source, these coordinates
have an integral right inverse. An operator clearing them then needs
no additional integrality hypothesis. -/

set_option autoImplicit false
set_option maxHeartbeats 760000
set_option maxRecDepth 15000

namespace LeanProofs.IPRA.Analysis.RationalLocalClearing

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalFullRankSolver (fullColumns leftInverse left_inverse subst_leftInverse)
open RationalIndependentColumns (right_of_equal_width)
open RationalLocalLattice (rowBasis rowBasisCoord rowBasisSpan subst_rowBasisCoord
  subst_rowBasisSpan subst_rowBasis rowBasisCoord_integral rowBasisSpan_integral row_basis_full
  row_basis_inverse_integral width_le)
open RationalLocalOptimalCarry (clearCost_congr_matEq)
open RationalMatrixAlgebra
open RationalPrimeValuation (nonzero value congr_value)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p P V F X A B C Y m b k d : PTm n}

theorem cost_of_left_section (hp : Γ ⊢[PRAAx] prime p)
    (hb : Γ ⊢[PRAAx] integralRect p B d k)
    (inv : Γ ⊢[PRAAx] matEq (matMul A B k d k) (identityMat k) k k)
    (nz : Γ ⊢[PRAAx] nonzero (determinant C k))
    (hc : Γ ⊢[PRAAx] integralRect p (matMul C A k k d) k d) :
    Γ ⊢[PRAAx] zle (ZT.ofNat (clearCost p A k d)) (value p (determinant C k)) := by
  let T := matMul C A k k d
  let K := matMul T B k d k
  have eq : Γ ⊢[PRAAx] matEq K C k k :=
    matEq_trans (matMul_assoc C A B k k d k)
      (matEq_trans (matMul_congr_right C k k k inv) (matMul_id_right C k k))
  have det := congr_value p _ _ hp nz (determinant_congr_matEq K C k eq)
  have int := integralRect_matMul p T B k d k hp hc hb
  have act := integralRect_congr_matEq p _ _ k d hp (wellFormedRect_matMul K A k k d)
    (matMul_congr_left A k k d eq) hc
  have bound := clearCost_le_det_val_of_left_integral p A K k d hp int det.andE₁ act
  exact PolynomialBisection.zle_congr rfl (ZT.toZ_eq det.andE₂) bound

def restrictedTarget (p P V F m b k d : PTm n) :=
  matMul (rowBasisCoord p V m k) (matMul P (rowBasisSpan p F b d) m b d) k m d

ipra_subst restrictedTarget [subst_matMul,subst_rowBasisCoord,subst_rowBasisSpan]

theorem target_cost (F d : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hv : Γ ⊢[PRAAx] le k m)
    (span : Γ ⊢[PRAAx] matEq (matMul V X m k b) P m b) :
    Γ ⊢[PRAAx] restrictionCost p P F m b d ≐
      clearCost p (restrictedTarget p P V F m b k d) k d := by
  let S := rowBasisSpan p F b d
  let Q := rowBasisCoord p V m k
  let R := matMul P S m b d
  have inSpan := matEq_trans (matEq_symm (matMul_assoc V X S m k b d))
    (matMul_congr_left S m b d span)
  have back := span_coordinates hp hv inSpan
  have eq := clearCost_congr_matEq p _ _ _ _ hp back
  exact le_antisymm (le_congr eq.eqSymm (.eqRefl _)
      (cost_integral_left p _ _ m k d hp (rowBasisSpan_integral p V m k hp hv)))
    (cost_integral_left p Q R k m d hp (rowBasisCoord_integral p V m k hp hv))

def targetSection (p V F m k d : PTm n) :=
  matMul (rowBasisCoord p F m d)
    (matMul V (leftInverse (rowBasis p V m k) k k) m k k) d m k

ipra_subst targetSection [subst_matMul,subst_rowBasisCoord,subst_rowBasis,subst_leftInverse]

theorem target_section (hp : Γ ⊢[PRAAx] prime p)
    (hv : Γ ⊢[PRAAx] fullColumns V m k)
    (hf : Γ ⊢[PRAAx] le d m)
    (incl : Γ ⊢[PRAAx] matEq (matMul F Y m d k) V m k)
    (fix : Γ ⊢[PRAAx] matEq (matMul P V m m k) V m k) :
    let T := targetSection p V F m k d
    Γ ⊢[PRAAx] integralRect p T d k ⋏
      matEq (matMul (restrictedTarget p P V F m m k d) T k d k) (identityMat k) k k := by
  intro T
  let E := rowBasis p V m k
  let Z := leftInverse E k k
  let W := matMul V Z m k k
  let S := rowBasisSpan p F m d
  let Q := rowBasisCoord p V m k
  have inv := right_of_equal_width (.eqRefl _) (left_inverse _ _ _ (row_basis_full hp hv))
  have span := matEq_trans (matEq_symm (matMul_assoc F Y Z m d k k))
    (matMul_congr_left Z m k k incl)
  have back := matEq_symm (span_coordinates hp hf span)
  have pw := matEq_trans (matEq_symm (matMul_assoc P V Z m m k k))
    (matMul_congr_left Z m k k fix)
  have act := matEq_trans (matMul_assoc P S T m m d k)
    (matEq_trans (matMul_congr_right P m m k back) pw)
  exact .andI (integralRect_matMul p _ W d m k hp (rowBasisCoord_integral p F m d hp hf)
      (row_basis_inverse_integral hp hv))
    (matEq_trans (matMul_assoc Q (matMul P S m m d) T k m d k)
      (matEq_trans (matMul_congr_right Q k m k act)
        (matEq_trans (matEq_symm (matMul_assoc Q V Z k m k k)) inv)))

#print axioms cost_of_left_section
#print axioms target_cost
#print axioms target_section

end LeanProofs.IPRA.Analysis.RationalLocalClearing
