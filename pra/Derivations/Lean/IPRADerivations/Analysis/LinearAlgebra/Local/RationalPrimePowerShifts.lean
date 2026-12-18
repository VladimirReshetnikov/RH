import IPRADerivations.Analysis.LinearAlgebra.Local.RationalOrbitOrder
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPrimePowerGap
import IPRADerivations.Analysis.Polynomials.RootFinding.RealRoots.PolynomialBisection
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Factorization.LogWeightValuation

/-! # Simultaneous bounds for the shifts I − U^j

For a primitive action of order p^(e+1), the prime-power part of j
measures the loss in passing to its j-th power. One level with
p^e ≥ T·J makes each normalized valuation for 1 ≤ j ≤ J at most 1/T.
-/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 15000

namespace LeanProofs.IPRA.Analysis.RationalMatrixValuation

open_ipra

open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (val cof_eq cof_not_dvd pw_val_pos val_dvd)
open LeanProofs.IPRA.AnalyticNumberTheory.LogWeight (val_le_of_small)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_le')
open RationalBlockTriangular (zeroMat)
open RationalCyclicAction (power power_integral orbitSum)
open RationalMatrixAlgebra
open RationalPrimeValuation (nonzero value)
open RationalScalarDeterminantGaussianEmbedding (determinant)

local notation "δ" => RationalCyclicAction.difference

variable {n : ℕ} {Γ : List (Fm PTm n)} {U m p j T J : PTm n}

theorem power_orbit_level (e : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (sum : Γ ⊢[PRAAx] matEq (orbitSum (power U m (pw p e)) m p) (zeroMat m m) m m)
    (hj : Γ ⊢[PRAAx] le one j) (small : Γ ⊢[PRAAx] lt j (pw p (succ e))) :
    Γ ⊢[PRAAx] matEq
      (orbitSum (power (power U m j) m (pw p (monus e (val p j)))) m p) (zeroMat m m) m m := by
  have h := val_le_of_small _ _ _ hp.andE₁ hj small
  have eq := (congrAp2 powF (eq_add_of_le h) (.eqRefl p)).eqTrans (pw_add _ _ _)
  refine orbit_stride_unit hp sum (cof_not_dvd hp.andE₁ (Common.pos_of_one_le hj)) ?_
  ipra_lc 𝔞 (pw p (monus e (val p j))) * natEq (cof_eq (m := j) hp.andE₁)
    - 𝔞 (quo j (pw p (val p j))) * natEq eq

theorem prime_power_gap_at (e : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (u : Γ ⊢[PRAAx] integralRect p U m m)
    (sum : Γ ⊢[PRAAx] matEq (orbitSum (power U m (pw p e)) m p) (zeroMat m m) m m)
    (hj : Γ ⊢[PRAAx] le one j) (small : Γ ⊢[PRAAx] lt j (pw p (succ e))) :
    let x := determinant (δ (power U m j) m) m
    let b := m * pw p (val p j)
    Γ ⊢[PRAAx] nonzero x ⋏
      zle (ZT.ofNat b) (ZT.ofNat (p*pw p e) * value p x) ⋏
      zle (ZT.ofNat (pw p e) * value p x) (ZT.ofNat b) := by
  have v := power_orbit_level e hp sum hj small
  have d := prime_power_gap _ hp (power_integral _ _ _ _ hp u) v
  have h := val_le_of_small _ _ _ hp.andE₁ hj small
  have eq := (congrAp2 powF (eq_add_of_le h) (.eqRefl p)).eqTrans (pw_add _ _ _)
  refine .andI d.andE₁ ?_
  let x := value p (determinant (δ (power U m j) m) m)
  refine .andI ?_ ?_
  · ipra_zle 𝔞 (pw p (val p j))*zsl d.andE₂.andE₁ with 𝔞 p*ZT.toZ Γ x*natEq eq
  · ipra_zle 𝔞 (pw p (val p j))*zsl d.andE₂.andE₂ with -ZT.toZ Γ x*natEq eq

theorem small_shifts (e : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (u : Γ ⊢[PRAAx] integralRect p U m m)
    (sum : Γ ⊢[PRAAx] matEq (orbitSum (power U m (pw p e)) m p) (zeroMat m m) m m)
    (hT : Γ ⊢[PRAAx] le one T) (level : Γ ⊢[PRAAx] le (T*J) (pw p e))
    (hj : Γ ⊢[PRAAx] le one j) (hJ : Γ ⊢[PRAAx] le j J) :
    let x := determinant (δ (power U m j) m) m
    Γ ⊢[PRAAx] nonzero x ⋏ zle (ZT.ofNat T * value p x) (ZT.ofNat m) := by
  have pos := pw_one_le (le_trans Common.one_le_two hp.andE₁) e
  have small : Γ ⊢[PRAAx] lt j (pw p (succ e)) := by
    ipra_rw [pw_succ] using [subst_lt]
    ipra_le 𝔞 (pw p e)*sl hp.andE₁ + sl pos + sl level + 𝔞 J*sl hT + sl hJ
  have d := prime_power_gap_at e hp u sum hj small
  have v := dvd_le' (pw_val_pos hp.andE₁) val_dvd (Common.pos_of_one_le hj)
  refine .andI d.andE₁ (PolynomialBisection.zle_scale_cancel pos ?_)
  ipra_zle 𝔞 T*zsl d.andE₂.andE₂ + 𝔞 m*(sl level + 𝔞 T*(sl hJ + sl v))

#print axioms power_orbit_level
#print axioms prime_power_gap_at
#print axioms small_shifts

end LeanProofs.IPRA.Analysis.RationalMatrixValuation
