import IPRADerivations.Analysis.LinearAlgebra.Local.RationalTorsionShifts

/-!
# Valuation of differences of powers of a torsion operator

Multiplication by any power of a finite-order rational operator preserves
the determinant valuation at every prime. This reduces U^a−U^(a+k) to
I−U^k even in a basis where the entries of U are not integral.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalCyclicAction

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (val)
open RationalDivision (rationalEq_symm rationalEq_trans)
open RationalLocalSmith (nonzero_multiply_iff)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub subst_matSub matMul_sub_right matSub_congr_matEq)
open RationalMatrixValuation (determinant_cyclic_power)
open RationalPrimeValuation (nonzero value congr_value value_power value_multiply)
open RationalPrimeValuationOrder (value_one zle_antisymm)
open RationalScalarDeterminantGaussianEmbedding (determinant subst_determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)} {U p m N k : PTm n}

theorem period_unit (hp : Γ ⊢[PRAAx] prime p) (hn : Γ ⊢[PRAAx] le one N)
    (per : Γ ⊢[PRAAx] matEq (power U m N) (identityMat m) m m) :
    Γ ⊢[PRAAx] nonzero (determinant U m) ⋏ ZT.eq (value p (determinant U m)) (ZT.ofNat zero) := by
  have one := value_one _ hp
  have e := rationalEq_trans (determinant_congr_matEq _ _ _ per) (determinant_identityMat _)
  have x := congr_value _ _ _ hp one.andE₁ (rationalEq_trans
    (rationalEq_symm (determinant_cyclic_power U m N)) e)
  ipra_rw [Common.pos_of_one_le hn,power_succ] at e using
    [RationalArgmin.subst_rationalEq,subst_determinant,subst_power]
  have prod := congr_value _ _ _ hp one.andE₁
    (rationalEq_trans (rationalEq_symm (determinant_matMul _ _ _)) e)
  have nz := ((nonzero_multiply_iff _ _).andE₁.impE prod.andE₁).andE₁
  have v := value_power _ _ N hp nz
  refine .andI nz (zle_antisymm (PolynomialBisection.zle_scale_cancel hn ?_)
    (PolynomialBisection.zle_scale_cancel hn ?_))
  · ipra_zle sl (le_refl zero) with ZT.toZ_eq v.andE₂ - ZT.toZ_eq x.andE₂ - ZT.toZ_eq one.andE₂
  · ipra_zle sl (le_refl zero) with -ZT.toZ_eq v.andE₂ + ZT.toZ_eq x.andE₂ + ZT.toZ_eq one.andE₂

theorem power_gap (U m a k : PTm n) :
    Γ ⊢[PRAAx] matEq (matSub (power U m a) (power U m (a+k)) m m)
      (matMul (power U m a) (difference (power U m k) m) m m m) m m :=
  matEq_symm (matEq_trans (matMul_sub_right _ _ _ _ _ _)
    (matSub_congr_matEq (matMul_id_right _ _ _) (matEq_symm (power_add _ _ _ _))))

theorem gap_value (a : PTm n) (hp : Γ ⊢[PRAAx] prime p) (hn : Γ ⊢[PRAAx] le one N)
    (per : Γ ⊢[PRAAx] matEq (power U m N) (identityMat m) m m)
    (nz : Γ ⊢[PRAAx] nonzero (determinant (difference (power U m k) m) m)) :
    let x := determinant (matSub (power U m a) (power U m (a+k)) m m) m
    Γ ⊢[PRAAx] nonzero x ⋏
      ZT.eq (value p x) (value p (determinant (difference (power U m k) m) m)) := by
  have u := period_unit hp hn per
  have pow := value_power _ _ a hp u.andE₁
  have pow' := congr_value _ _ _ hp pow.andE₁ (determinant_cyclic_power _ _ _)
  have mul := value_multiply _ _ _ hp pow'.andE₁ nz
  have gap := congr_value _ _ _ hp mul.andE₁ (rationalEq_trans
    (determinant_congr_matEq _ _ _ (power_gap U m a k)) (determinant_matMul _ _ _))
  refine .andI gap.andE₁ (ZT.derive ?_)
  rw [ZT.toZ_eq gap.andE₂,ZT.toZ_eq mul.andE₂,ZT.toZ_add,ZT.toZ_eq pow'.andE₂,
    ZT.toZ_eq pow.andE₂,ZT.toZ_mul,ZT.toZ_eq u.andE₂]
  ipra_close

theorem torsion_distance (a h : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (per : Γ ⊢[PRAAx] matEq (power U m (pw p (succ h))) (identityMat m) m m)
    (free : Γ ⊢[PRAAx] nonzero (determinant (difference (power U m (pw p h)) m) m))
    (hk : Γ ⊢[PRAAx] le one k) (order : Γ ⊢[PRAAx] le (val p k) h) :
    let x := determinant (matSub (power U m a) (power U m (a+k)) m m) m
    Γ ⊢[PRAAx] nonzero x ⋏
      ZT.eq (ZT.ofNat (pred p*pw p h) * value p x) (ZT.ofNat (m*pw p (val p k))) := by
  have s := torsion_radius h hp per free hk order
  have hn := Common.one_le_of_pos (Common.pos_pw (Common.pos_of_two_le hp.andE₁) (succ h))
  have g := gap_value a hp hn per s.andE₁
  refine .andI g.andE₁ (ZT.derive ?_)
  rw [ZT.toZ_mul,ZT.toZ_eq g.andE₂,← ZT.toZ_mul,ZT.toZ_eq s.andE₂]

#print axioms period_unit
#print axioms gap_value
#print axioms torsion_distance

end LeanProofs.IPRA.Analysis.RationalCyclicAction
