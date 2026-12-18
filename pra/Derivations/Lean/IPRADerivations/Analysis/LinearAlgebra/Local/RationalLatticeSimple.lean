import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLatticeDivisibility

/-!
# A row lattice of index p

An integral square W with determinant valuation one has no proper
intermediate lattice. If the rows of X are not all in W, the two
row families span the entire lattice. We extract explicit matrices
A, B satisfying I = A W + B X.
-/

set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 14500

namespace LeanProofs.IPRA.Analysis.RationalLatticeDivisibility

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalBlockMatrices (vcatMat subMat)
open RationalBlockTriangular (matAdd matMul_hcat_vcat)
open RationalLocalDefect (integralRect_subMat matEq_hcat_subMat)
open RationalLocalExceptional (matMul_add_right natVal)
open RationalLocalInversion (localSmithInv unimodular_of_det_val_zero)
open RationalLocalLattice (rowBasisCoord rowBasisCoord_integral integralRect_subMat_zero)
open RationalLocalModuleLength (subModLattice isModLattice modLen_add_det_val modLen_le_of_subModLattice
  modLattice_det_val_bounds subModLattice_sum_left subModLattice_sum_right sumModLattice
  isModLattice_sumModLattice subModLattice_trans)
open RationalMatrixAlgebra
open RationalPrimeValuation (value)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p W X m e : PTm n}

private theorem simple_sum (hp : Γ ⊢[PRAAx] prime p) (w : Γ ⊢[PRAAx] isModLattice p W m e)
    (small : Γ ⊢[PRAAx] ZT.eq (value p (determinant W m)) (ZT.ofNat one))
    (x : Γ ⊢[PRAAx] integralRect p X m m) (out : Γ ⊢[PRAAx] neg (subModLattice p X W m)) :
    let S := sumModLattice p W X m
    Γ ⊢[PRAAx] unimodular p S (localSmithInv p S m) m := by
  let S := sumModLattice p W X m
  let v := natVal p (determinant S m)
  have a := isModLattice_sumModLattice _ _ _ _ _ hp w x
  have b := subModLattice_sum_left _ _ _ _ _ hp w x
  have c := subModLattice_sum_right _ _ _ _ _ hp w x
  have vw := (modLattice_det_val_bounds _ _ _ _ hp w).andE₁
  have vs := (modLattice_det_val_bounds _ _ _ _ hp a).andE₁
  have h : Γ ⊢[PRAAx] natVal p (determinant W m) ≐ one := by
    have e : Γ ⊢[PRAAx] ZT.eq (ZT.ofNat (natVal p (determinant W m))) (ZT.ofNat one) := by
      refine ZT.derive ?_
      rw [ZT.toZ_eq vw,ZT.toZ_eq small]
    exact (add_zero _).eqSymm.eqTrans (e.eqTrans (add_zero _))
  have le : Γ ⊢[PRAAx] le v one := by
    unfold v S
    ipra_le sl (modLen_le_of_subModLattice _ _ _ _ _ hp w a b) with
      natEq (modLen_add_det_val _ _ _ _ hp a) - natEq (modLen_add_det_val _ _ _ _ hp w) + natEq h
  ipra_cases lt_or_eq_of_le le as [zeroCase,eq] with [hp,w,small,a,b,c,vs,out]
  · have z : _ ⊢[PRAAx] v ≐ zero := le_antisymm (Common.le_of_lt_succ zeroCase) (zero_le _)
    refine unimodular_of_det_val_zero _ _ _ hp a.andE₁ a.andE₂.andE₁ (ZT.derive ?_)
    rw [← ZT.toZ_eq vs]
    exact ZT.toZ_eq (u := ZT.ofNat v) (v := ZT.ofNat zero) (congrAdd z (.eqRefl zero))
  · have same : (v ≐ one) :: Γ ⊢[PRAAx] ZT.eq (value p (determinant W m)) (value p (determinant S m)) := by
      refine ZT.derive ?_
      unfold S
      rw [ZT.toZ_eq small,← ZT.toZ_eq vs]
      exact ZT.toZ_eq (u := ZT.ofNat one) (v := ZT.ofNat v) (congrAdd eq.eqSymm (.eqRefl zero))
    have rev := reverse hp (.andI w.andE₁ w.andE₂.andE₁) (.andI a.andE₁ a.andE₂.andE₁) b same
    exact (out.impE (subModLattice_trans hp a.andE₁ a.andE₂.andE₁ c rev)).botE _

private def coord (p W X m : PTm n) :=
  matMul (localSmithInv p (sumModLattice p W X m) m)
    (rowBasisCoord p (vcatMat W X m m m) (m+m) m) m m (m+m)

def firstCoeff (p W X m : PTm n) := subMat (coord p W X m) zero zero m m
def secondCoeff (p W X m : PTm n) := subMat (coord p W X m) zero m m m

theorem simple_span (hp : Γ ⊢[PRAAx] prime p) (w : Γ ⊢[PRAAx] isModLattice p W m e)
    (small : Γ ⊢[PRAAx] ZT.eq (value p (determinant W m)) (ZT.ofNat one))
    (x : Γ ⊢[PRAAx] integralRect p X m m) (out : Γ ⊢[PRAAx] neg (subModLattice p X W m)) :
    let A := firstCoeff p W X m
    let B := secondCoeff p W X m
    Γ ⊢[PRAAx] integralRect p A m m ⋏ integralRect p B m m ⋏
      matEq (identityMat m) (matAdd (matMul A W m m m) (matMul B X m m m) m m) m m := by
  have s := simple_sum hp w small x out
  let K := coord p W X m
  have k : Γ ⊢[PRAAx] integralRect p K m (m+m) :=
    integralRect_matMul _ _ _ _ _ _ hp s.andE₂.andE₁
      (rowBasisCoord_integral _ _ _ _ hp (le_add_right _ _))
  refine .andI (integralRect_subMat_zero _ _ _ _ _ _ (le_refl _) (le_add_right _ _) k)
    (.andI (integralRect_subMat _ _ _ _ _ _ _ _
      (le_congr (zero_add _).eqSymm (.eqRefl _) (le_refl _)) (le_refl _) k) ?_)
  exact matEq_trans (matEq_symm s.andE₂.andE₂.andE₂)
    (matEq_trans (matEq_symm (matMul_assoc _ _ _ _ _ _ _))
      (matEq_trans (matMul_congr_left _ _ _ _ (matEq_hcat_subMat K m m m))
        (matMul_hcat_vcat _ _ _ _ _ _ _ _)))

#print axioms simple_span

end LeanProofs.IPRA.Analysis.RationalLatticeDivisibility
