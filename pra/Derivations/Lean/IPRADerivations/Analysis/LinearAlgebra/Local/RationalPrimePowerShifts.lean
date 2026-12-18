import IPRADerivations.Analysis.LinearAlgebra.Local.RationalOrbitOrder
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPrimePowerRadius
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

theorem power_orbit_of_valuation (e : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (sum : Γ ⊢[PRAAx] matEq (orbitSum (power U m (pw p e)) m p) (zeroMat m m) m m)
    (hj : Γ ⊢[PRAAx] le one j) (h : Γ ⊢[PRAAx] le (val p j) e) :
    Γ ⊢[PRAAx] matEq
      (orbitSum (power (power U m j) m (pw p (monus e (val p j)))) m p) (zeroMat m m) m m := by
  have eq := (congrAp2 powF (eq_add_of_le h) (.eqRefl p)).eqTrans (pw_add _ _ _)
  refine orbit_stride_unit hp sum (cof_not_dvd hp.andE₁ (Common.pos_of_one_le hj)) ?_
  ipra_lc 𝔞 (pw p (monus e (val p j))) * natEq (cof_eq (m := j) hp.andE₁)
    - 𝔞 (quo j (pw p (val p j))) * natEq eq

theorem power_orbit_level (e : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (sum : Γ ⊢[PRAAx] matEq (orbitSum (power U m (pw p e)) m p) (zeroMat m m) m m)
    (hj : Γ ⊢[PRAAx] le one j) (small : Γ ⊢[PRAAx] lt j (pw p (succ e))) :
    Γ ⊢[PRAAx] matEq
      (orbitSum (power (power U m j) m (pw p (monus e (val p j)))) m p) (zeroMat m m) m m := by
  exact power_orbit_of_valuation e hp sum hj (val_le_of_small _ _ _ hp.andE₁ hj small)

theorem prime_power_radius_at (e : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (u : Γ ⊢[PRAAx] integralRect p U m m)
    (sum : Γ ⊢[PRAAx] matEq (orbitSum (power U m (pw p e)) m p) (zeroMat m m) m m)
    (hj : Γ ⊢[PRAAx] le one j) (h : Γ ⊢[PRAAx] le (val p j) e) :
    let x := determinant (δ (power U m j) m) m
    let b := m * pw p (val p j)
    Γ ⊢[PRAAx] nonzero x ⋏
      ZT.eq (ZT.ofNat (pred p*pw p e) * value p x) (ZT.ofNat b) := by
  have v := power_orbit_of_valuation e hp sum hj h
  have d := prime_power_radius _ hp (power_integral _ _ _ _ hp u) v
  have eq := (congrAp2 powF (eq_add_of_le h) (.eqRefl p)).eqTrans (pw_add _ _ _)
  have w := ZT.toZ_eq d.andE₂
  refine .andI d.andE₁ (ZT.derive ?_)
  simp only [ZT.toZ_mul,ZT.toZ_ofNat,Q.mk_mul,map_mul] at w ⊢
  rw [natEq eq]
  simp only [Q.mk_mul,map_mul]
  linear_combination Groth.ι (Q.mk Γ (pw p (val p j))) * w

private theorem pred_positive (hp : Γ ⊢[PRAAx] prime p) : Γ ⊢[PRAAx] le one (pred p) :=
  Order.le_of_lt_succ (a := one) (le_congr (.eqRefl two) (Common.pos_of_two_le hp.andE₁) hp.andE₁)

theorem radius_bound {x : PTm n} (e : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (level : Γ ⊢[PRAAx] le (T*pw p (val p j)) (pred p*pw p e))
    (eq : Γ ⊢[PRAAx] ZT.eq (ZT.ofNat (pred p*pw p e) * value p x) (ZT.ofNat (m*pw p (val p j)))) :
    Γ ⊢[PRAAx] zle (ZT.ofNat T * value p x) (ZT.ofNat m) := by
  have pos := pw_one_le (le_trans Common.one_le_two hp.andE₁) e
  apply PolynomialBisection.zle_scale_cancel (Common.one_le_mul _ _ (pred_positive hp) pos)
  ipra_zle 𝔞 m*sl level with -𝔞 T*ZT.toZ_eq eq

theorem exponent_of_radius_level (e : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hT : Γ ⊢[PRAAx] le one T)
    (level : Γ ⊢[PRAAx] le (T*pw p (val p j)) (pred p*pw p e)) :
    Γ ⊢[PRAAx] le (val p j) e := by
  have pos := pw_one_le (le_trans Common.one_le_two hp.andE₁) e
  have ltN : Γ ⊢[PRAAx] lt (pred p*pw p e) (pw p (succ e)) := by
    ipra_rw [pw_succ] using [subst_lt]
    ipra_le sl pos with 𝔞 (pw p e)*natEq (Common.pos_of_two_le hp.andE₁)
  ipra_cases (lt_or_le e (val p j)) as [bad,ok] with [hp,ltN,hT,level]
  · have w := pw_le_pw_exp (le_trans Common.one_le_two hp.andE₁) bad
    have b := le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right (pw p (val p j)) hT)
    exact le_lt_absurd _ (le_trans w (le_trans b level)) ltN
  · exact ok

theorem uniform_radius_level (e : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (level : Γ ⊢[PRAAx] le (T*J) (pw p e))
    (hj : Γ ⊢[PRAAx] le one j) (hJ : Γ ⊢[PRAAx] le j J) :
    Γ ⊢[PRAAx] le (T*pw p (val p j)) (pred p*pw p e) := by
  have v := dvd_le' (pw_val_pos hp.andE₁) val_dvd (Common.pos_of_one_le hj)
  ipra_le 𝔞 (pw p e)*sl (pred_positive hp) + sl level + 𝔞 T*(sl hJ + sl v)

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
  have size := uniform_radius_level e hp level hj hJ
  have d := prime_power_radius_at e hp u sum hj (exponent_of_radius_level e hp hT size)
  exact .andI d.andE₁ (radius_bound e hp size d.andE₂)

#print axioms power_orbit_of_valuation
#print axioms exponent_of_radius_level
#print axioms prime_power_radius_at
#print axioms radius_bound
#print axioms uniform_radius_level
#print axioms power_orbit_level
#print axioms prime_power_gap_at
#print axioms small_shifts

end LeanProofs.IPRA.Analysis.RationalMatrixValuation
