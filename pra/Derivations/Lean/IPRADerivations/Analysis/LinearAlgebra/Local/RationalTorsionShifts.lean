import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPrimePowerShifts

/-! # Bounds for rational torsion actions in arbitrary coordinates

A finite orbit supplies the integral lattice, so the entries of U
may have denominators divisible by p. The only order tests are
U^(p^(e+1)) = I and invertibility of I − U^(p^e).
-/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 15000

namespace LeanProofs.IPRA.Analysis.RationalCyclicAction

open_ipra

open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (val)
open RationalDivision (rationalEq_symm)
open RationalMatrixAlgebra
open RationalMatrixValuation (prime_power_radius_at radius_bound exponent_of_radius_level uniform_radius_level)
open RationalPrimeValuation (nonzero value congr_value)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)} {U m p j T J : PTm n}

theorem prime_period (e : PTm n)
    (per : Γ ⊢[PRAAx] matEq (power U m (pw p (succ e))) (identityMat m) m m) :
    Γ ⊢[PRAAx] matEq (power (power U m (pw p e)) m p) (identityMat m) m m := by
  ipra_rw [pw_succ,mul_comm (pw p e) p] at per using [subst_matEq,subst_power]
  exact matEq_trans (power_mul _ _ _ _) per

theorem torsion_radius (e : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (per : Γ ⊢[PRAAx] matEq (power U m (pw p (succ e))) (identityMat m) m m)
    (free : Γ ⊢[PRAAx] nonzero (determinant (difference (power U m (pw p e)) m) m))
    (hj : Γ ⊢[PRAAx] le one j) (order : Γ ⊢[PRAAx] le (val p j) e) :
    let x := determinant (difference (power U m j) m) m
    Γ ⊢[PRAAx] nonzero x ⋏
      ZT.eq (ZT.ofNat (pred p*pw p e) * value p x) (ZT.ofNat (m*pw p (val p j))) := by
  have hn := pw_one_le (le_trans Common.one_le_two hp.andE₁) (succ e)
  have rank := periodBasis_full U m hp hn
  have u := periodOperator_integral hp hn per
  have period := period_conjugate rank per
  have d := congr_value _ _ _ hp free (shift_conjugate U _ rank)
  have sum := orbit_zero_of_period (prime_period e period) d.andE₁
  have shift := prime_power_radius_at e hp u sum hj order
  have c := congr_value _ _ _ hp shift.andE₁ (rationalEq_symm (shift_conjugate U j rank))
  refine .andI c.andE₁ (ZT.derive ?_)
  rw [ZT.toZ_mul,ZT.toZ_eq c.andE₂,← ZT.toZ_mul,ZT.toZ_eq shift.andE₂]

theorem torsion_shifts (e : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (per : Γ ⊢[PRAAx] matEq (power U m (pw p (succ e))) (identityMat m) m m)
    (free : Γ ⊢[PRAAx] nonzero (determinant (difference (power U m (pw p e)) m) m))
    (hT : Γ ⊢[PRAAx] le one T) (level : Γ ⊢[PRAAx] le (T*J) (pw p e))
    (hj : Γ ⊢[PRAAx] le one j) (hJ : Γ ⊢[PRAAx] le j J) :
    let x := determinant (difference (power U m j) m) m
    Γ ⊢[PRAAx] nonzero x ⋏ zle (ZT.ofNat T * value p x) (ZT.ofNat m) := by
  have size := uniform_radius_level e hp level hj hJ
  have a := torsion_radius e hp per free hj (exponent_of_radius_level e hp hT size)
  exact .andI a.andE₁ (radius_bound e hp size a.andE₂)

#print axioms torsion_radius
#print axioms prime_period
#print axioms torsion_shifts

end LeanProofs.IPRA.Analysis.RationalCyclicAction
