import IPRADerivations.Analysis.LinearAlgebra.Local.RationalDeterminantValuation
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLatticeResidue

/-!
# The lattice gauge and the determinant in residue dimension one

If W has determinant valuation one, an integral operator X commuting
with W and of finite depth k factors as a unit times W^k. Its
determinant has valuation k. Thus a finite gauge upper bound gives
an upper bound for an actual nonzero determinant.
-/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 14500

namespace LeanProofs.IPRA.Analysis.RationalLatticeDivisibility

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open Polynomials.Valuations
open RationalCyclicAction (commutes commute_power flip power power_zero power_succ subst_power)
open RationalDeterminantPrimeIntegral (determinant_integral)
open RationalKernelProduct (cancel_right)
open RationalLocalExceptional (natVal)
open RationalLocalInversion (localSmithInv)
open RationalLocalModuleLength (isModLattice subModLattice subModLattice_factor subModLattice_congr_matEq
  natVal_eq_value)
open RationalDeterminantValuation (det_val_mul_right)
open RationalMatrixAlgebra
open RationalPrimeValuation (nonzero value congr_value)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p W X Y Z m d k v : PTm n}

theorem power_first (W m : PTm n) : Γ ⊢[PRAAx] matEq (power W m one) W m m := by
  ipra_rw [power_succ W m zero,power_zero] using [subst_matEq,subst_matMul]
  exact matMul_id_right _ _ _

private theorem quotient_commutes (nz : Γ ⊢[PRAAx] nonzero (determinant Z m))
    (e : Γ ⊢[PRAAx] matEq X (matMul Y Z m m m) m m) (x : Γ ⊢[PRAAx] commutes X W m)
    (z : Γ ⊢[PRAAx] commutes Z W m) : Γ ⊢[PRAAx] commutes Y W m := by
  refine cancel_right nz (matEq_trans (matMul_assoc _ _ _ _ _ _ _) ?_)
  refine matEq_trans (matMul_congr_right _ _ _ _ (matEq_symm z))
    (matEq_trans (matEq_symm (matMul_assoc _ _ _ _ _ _ _)) ?_)
  exact matEq_trans (matMul_congr_left _ _ _ _ (matEq_symm e)) (matEq_trans x
    (matEq_trans (matMul_congr_right _ _ _ _ e) (matEq_symm (matMul_assoc _ _ _ _ _ _ _))))

private theorem quotient_primitive (hp : Γ ⊢[PRAAx] prime p) (w : Γ ⊢[PRAAx] basis p W m)
    (e : Γ ⊢[PRAAx] matEq X (matMul Y (power W m k) m m m) m m)
    (out : Γ ⊢[PRAAx] neg (depth p W m X (succ k))) :
    Γ ⊢[PRAAx] neg (subModLattice p Y W m) := by
  apply Prf.impI
  have a : subModLattice p Y W m :: Γ ⊢[PRAAx] basis p (power W m one) m := (power_basis one hp.wk w.wk).andE₁
  have y := subModLattice_congr_matEq hp.wk w.andE₁.wk w.andE₂.wk a.andE₁ a.andE₂
    (matEq_refl Y m m) (matEq_symm (power_first W m)) Prf.hyp0
  have b := depth_mul hp.wk w.wk (flip (commute_power k (matEq_refl _ _ _))) y
    (depth_power k hp.wk w.wk)
  have l : Γ ⊢[PRAAx] k+one ≐ succ k := by ipra_ring
  ipra_rw [l.wk] at b using [subst_depth]
  exact out.wk.impE (transfer hp.wk e.wk b)

theorem determinant_of_depth (a : Γ ⊢[PRAAx] valid p W m d)
    (w : Γ ⊢[PRAAx] isModLattice p W m one)
    (small : Γ ⊢[PRAAx] ZT.eq (value p (determinant W m)) (ZT.ofNat one))
    (c : Γ ⊢[PRAAx] commutes X W m) (x : Γ ⊢[PRAAx] depth p W m X k)
    (out : Γ ⊢[PRAAx] neg (depth p W m X (succ k))) :
    Γ ⊢[PRAAx] nonzero (determinant X m) ⋏ ZT.eq (value p (determinant X m)) (ZT.ofNat k) := by
  have hp := a.andE₁
  have b := a.andE₂.andE₂.andE₁
  have pk := power_basis k hp b
  have e := subModLattice_factor (B₁ := X) hp pk.andE₁.andE₁ pk.andE₁.andE₂
  have q := quotient_commutes pk.andE₁.andE₂ e c (flip (commute_power k (matEq_refl _ _ _)))
  have u := residue_unit hp w small a.andE₂.andE₂.andE₂ q x (quotient_primitive hp b e out)
  have y := det_val_mul_right hp u.andE₁ pk.andE₁.andE₂
  have z := congr_value _ _ _ hp y.andE₁ (determinant_congr_matEq _ _ _ e)
  refine .andI z.andE₁ (ZT.derive ?_)
  rw [ZT.toZ_eq z.andE₂,ZT.toZ_eq y.andE₂,ZT.toZ_add,ZT.toZ_eq u.andE₂,
    ZT.toZ_eq pk.andE₂,ZT.toZ_mul,ZT.toZ_eq small]
  simp [ZT.toZ_ofNat]

private theorem equal_nat {s t : PTm n} {a : ZT n} (l : Γ ⊢[PRAAx] ZT.eq (ZT.ofNat s) a)
    (b : Γ ⊢[PRAAx] ZT.eq a (ZT.ofNat t)) : Γ ⊢[PRAAx] s ≐ t := by
  have e : Γ ⊢[PRAAx] ZT.eq (ZT.ofNat s) (ZT.ofNat t) := by
    refine ZT.derive ?_
    rw [ZT.toZ_eq l,ZT.toZ_eq b]
  exact (add_zero _).eqSymm.eqTrans (e.eqTrans (add_zero _))

theorem gauge_determinant (a : Γ ⊢[PRAAx] valid p W m d)
    (w : Γ ⊢[PRAAx] isModLattice p W m one)
    (small : Γ ⊢[PRAAx] ZT.eq (value p (determinant W m)) (ZT.ofNat one))
    (c : Γ ⊢[PRAAx] commutes X W m) (x : Γ ⊢[PRAAx] integralRect p X m m)
    (f : Γ ⊢[PRAAx] valIsFin (gauge p W m d X)) :
    Γ ⊢[PRAAx] nonzero (determinant X m) ⋏
      valEq (gauge p W m d X) (valFin (natVal p (determinant X m)) d) := by
  ipra_cases gauge_measured a x as [inf,fin] with [a,w,small,c,x,f]
  · exact (valIsFin_and_valIsInf_absurd f inf.andE₁).botE _
  · have t := determinant_of_depth a w small c fin.andE₂.andE₁ fin.andE₂.andE₂
    have l := natVal_eq_value _ _ a.andE₁
      (determinant_integral _ _ _ a.andE₁ (integralMatrix_of_integralRect x)) t.andE₁
    refine .andI t.andE₁ (valEq_trans fin.andE₁ (valEq_of_eq ?_))
    have zz := equal_nat l t.andE₂
    ipra_rw [zz] using [subst_valFin]

#print axioms determinant_of_depth
#print axioms gauge_determinant

end LeanProofs.IPRA.Analysis.RationalLatticeDivisibility
