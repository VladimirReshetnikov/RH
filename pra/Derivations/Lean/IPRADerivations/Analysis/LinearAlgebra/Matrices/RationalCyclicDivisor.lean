import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCyclicCopies
import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.IntegralTail
import IPRADerivations.Analysis.Polynomials.RootFinding.RealRoots.PolynomialBisection

/-! # A local divisibility test for cyclic factors

For a positive index i test divisibility by the i-th power of the
factor. An integral matrix gives a nonnegative charge for I − U,
so it is legitimate to discard the extra exponent afterwards.
-/

set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 15000

namespace LeanProofs.IPRA.Analysis.RationalCyclicAction

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalArithmetic (multiply subst_multiply)
open RationalDeterminantPrimeFloor (integral_nonnegative)
open RationalDeterminantPrimeIntegral (integral)
open RationalDivision (divide subst_divide)
open RationalMatrixAlgebra (integralRect integralMatrix_of_integralRect)
open RationalPrimeValuation (nonzero value ratio subst_ratio value_ratio value_power value_multiply
  value_nonnegative_of_integral)
open RationalPrimeValuationOrder (value_divide integral_divide_of_le)
open RationalScalarDeterminantGaussianEmbedding (determinant subst_determinant)
open RationalScalarPowerGaussianEmbedding renaming power → raiseTo

variable {n : ℕ} {Γ : List (Fm PTm n)} {p U m x T e i : PTm n}

def divisor (p U m x T e i : PTm n) :=
  let D := determinant (difference U m) m
  divide (multiply (ratio p m zero) (raiseTo D (T*two*e))) (raiseTo x (T*i))

ipra_subst divisor [subst_divide,subst_multiply,subst_ratio,subst_determinant,
  subst_difference,RationalScalarPowerGaussianEmbedding.subst_power]

theorem divisor_cost (hp : Γ ⊢[PRAAx] prime p)
    (free : Γ ⊢[PRAAx] nonzero (determinant (difference U m) m))
    (hx : Γ ⊢[PRAAx] nonzero x)
    (h : Γ ⊢[PRAAx] integral p (divisor p U m x T e i)) :
    Γ ⊢[PRAAx] zle (ZT.ofNat (T*i)*value p x)
      (ZT.ofNat m+ZT.ofNat (T*two*e)*value p (determinant (difference U m) m)) := by
  have a := value_ratio p m zero hp
  have b := value_power _ _ (T*two*e) hp free
  have c := value_multiply _ _ _ hp a.andE₁ b.andE₁
  have d := value_power _ _ (T*i) hp hx
  have f := value_divide _ _ _ hp c.andE₁ d.andE₁
  dsimp only [divisor] at h
  have unit : Γ ⊢[PRAAx] ZT.eq (value p (ratio p m zero)) (ZT.ofNat m) := a.andE₂
  ipra_zle zsl (value_nonnegative_of_integral hp h) with
    -(ZT.toZ_eq f.andE₂ + ZT.toZ_eq c.andE₂ + ZT.toZ_eq unit +
      ZT.toZ_eq b.andE₂ - ZT.toZ_eq d.andE₂)

theorem divisor_of_cost (hp : Γ ⊢[PRAAx] prime p)
    (free : Γ ⊢[PRAAx] nonzero (determinant (difference U m) m))
    (hx : Γ ⊢[PRAAx] nonzero x)
    (h : Γ ⊢[PRAAx] zle (ZT.ofNat (T*i)*value p x)
      (ZT.ofNat m+ZT.ofNat (T*two*e)*value p (determinant (difference U m) m))) :
    Γ ⊢[PRAAx] integral p (divisor p U m x T e i) := by
  have c := value_ratio p m zero hp
  have d := value_power p _ (T*two*e) hp free
  have f := value_multiply _ _ _ hp c.andE₁ d.andE₁
  have g := value_power p x (T*i) hp hx
  have unit : Γ ⊢[PRAAx] ZT.eq (value p (ratio p m zero)) (ZT.ofNat m) := c.andE₂
  have cmp : Γ ⊢[PRAAx] zle (value p (raiseTo x (T*i)))
      (value p (multiply (ratio p m zero)
        (raiseTo (determinant (difference U m) m) (T*two*e)))) := by
    ipra_zle zsl h with ZT.toZ_eq f.andE₂ + ZT.toZ_eq unit + ZT.toZ_eq d.andE₂ - ZT.toZ_eq g.andE₂
  unfold divisor
  exact integral_divide_of_le hp g.andE₁ (.impI cmp.wk)

theorem single_cost (hp : Γ ⊢[PRAAx] prime p)
    (int : Γ ⊢[PRAAx] integralRect p U m m)
    (free : Γ ⊢[PRAAx] nonzero (determinant (difference U m) m))
    (hx : Γ ⊢[PRAAx] nonzero x) (hi : Γ ⊢[PRAAx] le one i)
    (h : Γ ⊢[PRAAx] integral p (divisor p U m x T e i)) :
    Γ ⊢[PRAAx] zle (ZT.ofNat T*value p x)
      (ZT.ofNat m+ZT.ofNat (T*two*e)*value p (determinant (difference U m) m)) := by
  have cost := divisor_cost hp free hx h
  have pos := integral_nonnegative _ _ _ hp
    (integralMatrix_of_integralRect (difference_integral _ _ _ hp int))
  apply PolynomialBisection.zle_scale_cancel hi
  refine zle_of_comb (zsl cost + sl hi*(𝔞 m + 𝔞 (T*two*e)*zsl pos)) ?_ (by znn)
  ipra_close [sl_def,one]

theorem copied_cost (P : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (int : Γ ⊢[PRAAx] integralRect p U m m)
    (free : Γ ⊢[PRAAx] nonzero (determinant (difference U m) m))
    (hx : Γ ⊢[PRAAx] nonzero x) (hi : Γ ⊢[PRAAx] le one i)
    (h : Γ ⊢[PRAAx] integral p (divisor p U m x T e i)) :
    let z := determinant (difference (copies U m P) (m*P)) (m*P)
    Γ ⊢[PRAAx] nonzero z ⋏ zle (ZT.ofNat T*(ZT.ofNat P*value p x))
      (ZT.ofNat (m*P)+ZT.ofNat (T*two*e)*value p z) := by
  have hP := value_difference_copies P hp free
  have cost := single_cost hp int free hx hi h
  refine .andI hP.andE₁ ?_
  ipra_zle 𝔞 P*zsl cost with 𝔞 (T*two*e)*ZT.toZ_eq hP.andE₂

#print axioms divisor_cost
#print axioms divisor_of_cost
#print axioms single_cost
#print axioms copied_cost

end LeanProofs.IPRA.Analysis.RationalCyclicAction
