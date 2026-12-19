import IPRADerivations.Analysis.LinearAlgebra.Local.RationalDeterminantValuation
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLocalJacobi
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLocalTiltingDescent
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixTraceAndProjectors
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPrimeDivisibility

/-!
# Right divisibility by an integral matrix at a prime

Use the existing local Smith quotient for row-lattice containment.
Two full lattices with the same determinant valuation are equal as
soon as one inclusion holds. The statement needs no precision cutoff.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 10000

namespace LeanProofs.IPRA.Analysis.RationalLatticeDivisibility

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalBlockTriangular (matAdd integralRect_matAdd)
open RationalDivision (rationalEq_refl)
open RationalLocalExceptional (matMul_add_left)
open RationalLocalInversion (localSmithInv unimodular_of_det_val_zero scaleMat integralRect_scaleMat
  scaleMat_mul_left scaleMat_congr_matEq)
open RationalLocalJacobi (val_determinant_scaleMat_id)
open RationalLocalModuleLength (subModLattice subModLattice_factor subModLattice_of_factor pPow
  pPow_props scaleMat_pPow_pInvPow)
open RationalLocalTiltingDescent (integralRect_matSub)
open RationalDeterminantValuation (det_val_split_mul)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub matMul_sub_left matAdd_sub_cancel)
open RationalMatrixValuation (bound divide_integral)
open RationalPrimeValuation (nonzero value subst_nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant subst_determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A B X Y Z p m : PTm n}

def basis (p A m : PTm n) :=
  integralRect p A m m ⋏ nonzero (determinant A m)
ipra_subst basis [subst_integralRect,subst_nonzero,subst_determinant]

theorem transfer (hp : Γ ⊢[PRAAx] prime p) (e : Γ ⊢[PRAAx] matEq X Y m m)
    (a : Γ ⊢[PRAAx] subModLattice p Y B m) : Γ ⊢[PRAAx] subModLattice p X B m :=
  integralRect_congr_matEq _ _ _ _ _ hp (wellFormedRect_matMul _ _ _ _ _)
    (matMul_congr_left _ _ _ _ e) a

theorem add (hp : Γ ⊢[PRAAx] prime p)
    (x : Γ ⊢[PRAAx] subModLattice p X B m) (y : Γ ⊢[PRAAx] subModLattice p Y B m) :
    Γ ⊢[PRAAx] subModLattice p (matAdd X Y m m) B m :=
  integralRect_congr_matEq _ _ _ _ _ hp (wellFormedRect_matMul _ _ _ _ _)
    (matMul_add_left _ _ _ _ _ _) (integralRect_matAdd _ _ _ _ _ hp x y)

theorem sub (hp : Γ ⊢[PRAAx] prime p)
    (x : Γ ⊢[PRAAx] subModLattice p X B m) (y : Γ ⊢[PRAAx] subModLattice p Y B m) :
    Γ ⊢[PRAAx] subModLattice p (matSub X Y m m) B m :=
  integralRect_congr_matEq _ _ _ _ _ hp (wellFormedRect_matMul _ _ _ _ _)
    (matMul_sub_left _ _ _ _ _ _) (integralRect_matSub hp x y)

theorem of_difference (hp : Γ ⊢[PRAAx] prime p)
    (xy : Γ ⊢[PRAAx] subModLattice p (matSub X Y m m) B m)
    (y : Γ ⊢[PRAAx] subModLattice p Y B m) : Γ ⊢[PRAAx] subModLattice p X B m :=
  transfer hp (matEq_symm (matAdd_sub_cancel _ _ _ _)) (add hp xy y)

theorem left_mul (hp : Γ ⊢[PRAAx] prime p) (x : Γ ⊢[PRAAx] integralRect p X m m)
    (y : Γ ⊢[PRAAx] subModLattice p Y B m) :
    Γ ⊢[PRAAx] subModLattice p (matMul X Y m m m) B m :=
  integralRect_congr_matEq _ _ _ _ _ hp (wellFormedRect_matMul _ _ _ _ _)
    (matMul_assoc _ _ _ _ _ _ _) (integralRect_matMul _ _ _ _ _ _ hp x y)

/-- Equal local determinant valuations turn containment into equality. -/
theorem reverse (hp : Γ ⊢[PRAAx] prime p) (a : Γ ⊢[PRAAx] basis p A m)
    (b : Γ ⊢[PRAAx] basis p B m) (subAB : Γ ⊢[PRAAx] subModLattice p A B m)
    (eq : Γ ⊢[PRAAx] ZT.eq (value p (determinant A m)) (value p (determinant B m))) :
    Γ ⊢[PRAAx] subModLattice p B A m := by
  let quot := matMul A (localSmithInv p B m) m m m
  have fac := subModLattice_factor (B₁ := A) hp b.andE₁ b.andE₂
  have det := det_val_split_mul hp fac a.andE₂
  have v : Γ ⊢[PRAAx] ZT.eq (value p (determinant quot m)) (ZT.ofNat zero) := by
    refine ZT.derive ?_
    have e := ZT.toZ_eq det.andE₂.andE₂
    rw [ZT.toZ_add,ZT.toZ_eq eq] at e
    unfold quot
    simp only [ZT.toZ_ofNat,Q.mk_zero,map_zero]
    linear_combination -e
  have u := unimodular_of_det_val_zero _ _ _ hp subAB det.andE₁ v
  refine subModLattice_of_factor hp a.andE₁ a.andE₂ u.andE₂.andE₁ (matEq_symm ?_)
  exact matEq_trans (matMul_congr_right _ _ _ _ fac)
    (matEq_trans (matEq_symm (matMul_assoc _ _ _ _ _ _ _))
      (matEq_trans (matMul_congr_left _ _ _ _ u.andE₂.andE₂.andE₂) (matMul_id_left _ _ _)))

def scalar (p m : PTm n) := scaleMat (pPow p one) (identityMat m) m m
ipra_subst scalar [RationalLocalInversion.subst_scaleMat,RationalLocalModuleLength.subst_pPow,
  subst_identityMat]

theorem scalar_basis (m : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] basis p (scalar p m) m ⋏
      ZT.eq (value p (determinant (scalar p m) m)) (ZT.ofNat m) := by
  have q := pPow_props _ one hp
  have d := val_determinant_scaleMat_id _ _ m hp q.andE₂.andE₁
  refine .andI (.andI (integralRect_scaleMat _ _ _ _ _ hp q.andE₁
    (integralRect_identityMat _ _ hp)) d.andE₁) (ZT.derive ?_)
  unfold scalar
  rw [ZT.toZ_eq d.andE₂,ZT.toZ_mul,ZT.toZ_eq q.andE₂.andE₂]
  ipra_close [one]

theorem scalar_multiple (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] bound p A m m (ZT.ofNat one)) :
    Γ ⊢[PRAAx] subModLattice p A (scalar p m) m := by
  have s := (scalar_basis m hp).andE₁
  refine subModLattice_of_factor hp s.andE₁ s.andE₂ (divide_integral hp h) (matEq_symm ?_)
  exact matEq_trans (scaleMat_mul_left _ _ _ _ _ _)
    (matEq_trans (scaleMat_congr_matEq (rationalEq_refl _) (matMul_id_right _ _ _))
      (scaleMat_pPow_pInvPow _ _ _ _ _ hp))

#print axioms reverse
#print axioms scalar_basis
#print axioms scalar_multiple

end LeanProofs.IPRA.Analysis.RationalLatticeDivisibility
