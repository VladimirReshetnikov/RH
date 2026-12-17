import IPRADerivations.Algebra.FiniteSeries.TranslatedSpeed
import IPRADerivations.Algebra.PolynomialWords.QuadraticSplitting

/-! # A square root of `−δ` in every packet modulo `p^k` at a split prime

`translated_speed` adjoins a square root of `−δ` at a prime where `X² + δ` has
no root. At a prime `p` where it has a root `x` modulo `p`, every coefficient
packet modulo `p^k` already contains one: `splitSpeed p k F R S δ x` is the
Newton iterate of `padic_square_root` started at the scalar `x`, and
`split_speed` proves `α² = −δ`, that `α` is fixed by the unit, and
`α = x·1 + p·C`. The hypotheses are `p ∤ 2`, `p ∤ δ` and `p ∣ x² + δ`.

`split_speed_of_residue` supplies the root from quadratic reciprocity: for a
prime `q ≡ 3 (mod 4)` and an odd prime `p ≠ q` that is a square modulo `q`
(`PolynomialWords.root_of_residue`), every packet modulo `p^k` contains a
square root of `−q`. Both primes are terms. -/

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open MonicCoefficients (monic_unit_action)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic (primePowerInverse)
open LeanProofs.IPRA.DiophantineNumberTheory.ModularCertificate (rem_add_congr)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_mul' eq_of_dvd')
open LeanProofs.IPRA.DiophantineNumberTheory.QuadraticReciprocityGoal (signBit)
open LeanProofs.IPRA.Algebra.PolynomialWords (root_of_residue prime_dvd_prime_eq)

variable [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
  {n : ℕ} {Γ : List (Fm PTm n)}

/-- The square root of `−δ` modulo `p^k` near the scalar `x`, where `p ∣ x² + δ`. -/
def splitSpeed (p k F R S δ x : PTm n) : PTm n :=
  let q := pw p k
  let unit := coeffUnit q F R S
  nthRootIter q F R S (coeffNeg q F (coeffScalar q F R S δ)) two (coeffScale q F x unit)
    (coeffScale q F (primePowerInverse p one two) (coeffScale q F (primePowerInverse p one x) unit)) k

theorem split_speed (p k F R S δ x : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le one k) (hF : Γ ⊢[PRAAx] le one F)
    (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (h2 : Γ ⊢[PRAAx] neg (rem two p ≐ zero)) (hδ : Γ ⊢[PRAAx] neg (rem δ p ≐ zero))
    (hx : Γ ⊢[PRAAx] rem (x * x + δ) p ≐ zero) :
    let q := pw p k
    let α := splitSpeed p k F R S δ x
    ∃ Cw : PTm n, Γ ⊢[PRAAx] coeffMul q F R S (coeffUnit q F R S) α ≐ α ⋏
      coeffMul q F R S α α ≐ coeffScale q F (pred q) (coeffScalar q F R S δ) ⋏
      α ≐ coeffAdd q F (coeffScale q F x (coeffUnit q F R S)) (coeffScale q F p Cw) := by
  intro q α
  letI : UnitalCoefficients := ⟨fun q F R S A hq hF hR => monic_unit_action q F R S A hq hF hR⟩
  let unit := coeffUnit q F R S
  let sδ := coeffScalar q F R S δ
  let C := coeffNeg q F sδ
  let inv2 := primePowerInverse p one two
  let t := primePowerInverse p one x
  let w0 := coeffScale q F x unit
  let t0 := coeffScale q F t unit
  let m := quo (x * x + δ) p
  let a0 := coeffScale q F m unit
  let b0 := coeffNeg q F (coeffScale q F (quo (x * t) p) unit)
  have hp2 := hp.andE₁
  have hq : Γ ⊢[PRAAx] le two q := le_trans hp2 (le_base_pw hk)
  have pos := le_trans Common.one_le_two hq
  have pp := prime_eq_succ_pred hp
  have hxu : Γ ⊢[PRAAx] neg (rem x p ≐ zero) := by
    refine .impI ?_
    have dxx : ((rem x p ≐ zero) :: Γ) ⊢[PRAAx] rem (x * x) p ≐ zero := dvd_mul' pp.wk x Prf.hyp0
    have e := rem_add_congr pp.wk (dxx.eqTrans (rem_zero p).eqSymm) (.eqRefl (rem δ p))
    exact hδ.wk.impE ((congrAp2 remF (zero_add δ).eqSymm (.eqRefl p)).eqTrans (e.eqSymm.eqTrans hx.wk))
  have hinv2 : Γ ⊢[PRAAx] rem (two * inv2) p ≐ one := prime_inverse_rem p two hp h2
  have hxt : Γ ⊢[PRAAx] rem (x * t) p ≐ one := prime_inverse_rem p x hp hxu
  have hC : Γ ⊢[PRAAx] coeffScale q F one C ≐ C := coeff_neg_red q F sδ pos
  have hw0 : Γ ⊢[PRAAx] coeffScale q F one w0 ≐ w0 := coeff_scale_one_scale q F x unit pos
  have hsc : Γ ⊢[PRAAx] coeffScale q F one sδ ≐ sδ := coeff_scale_one_scale q F δ unit pos
  have smul : ∀ u v : PTm n, Γ ⊢[PRAAx] coeffMul q F R S (coeffScale q F u unit) (coeffScale q F v unit) ≐
      coeffScale q F (u * v) unit := fun u v =>
    (coeff_scalar_left q F R S u _ _ pos).eqTrans
      ((scalar_right_congr q F u (coeff_scalar_right q F R S v _ _ pos hF)).eqTrans
        ((scale_mul q F u v _ pos).eqTrans
          (scalar_right_congr q F (u * v) (unit_square q F R S hq hF hR))))
  have hdiv : Γ ⊢[PRAAx] x * x + δ ≐ p * m := eq_of_dvd' pp hx
  have hw0_sq : Γ ⊢[PRAAx] coeffSub q F (coeffMul q F R S w0 w0) C ≐ coeffScale q F p a0 := by
    refine (sum_congr q F (smul x x) (coeff_neg_neg_of_red q F sδ pos hsc)).eqTrans ?_
    refine (scalar_add_vec q F (x * x) δ unit pos).eqSymm.eqTrans ?_
    refine (coeff_scale_congr_scalar q F unit hdiv).eqTrans ?_
    exact (scale_mul q F p m unit pos).eqSymm
  have ht0 : Γ ⊢[PRAAx] coeffSub q F unit (coeffMul q F R S w0 t0) ≐ coeffScale q F p b0 :=
    (coeffSub_congr q F (.eqRefl unit) (smul x t)).eqTrans
      (unit_sub_scale_mul_of_rem_one q F R S p x t hp2 hq hF hR hxt)
  have hLift := padic_square_root p k F R S C inv2 w0 t0 a0 b0 hp2 hk hF hR hC hinv2 hw0 hw0_sq ht0
  refine ⟨_, .andI ?_ (.andI hLift.andE₂.andE₂.andE₁ hLift.andE₂.andE₂.andE₂.andE₂)⟩
  exact coeff_unit_mul_of_red q F R S _ hq hF hR hLift.andE₁

/-- A prime `q ≡ 3 (mod 4)` and an odd prime `p ≠ q` that is a square modulo `q`: every packet
modulo `p^k` contains a square root of `−q`. -/
theorem split_speed_of_residue (p q k F R S : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] prime q)
    (op : Γ ⊢[PRAAx] par p ≐ one) (h2 : Γ ⊢[PRAAx] neg (rem two p ≐ zero))
    (oq : Γ ⊢[PRAAx] par q ≐ one) (h3q : Γ ⊢[PRAAx] par (half q) ≐ one)
    (ne : Γ ⊢[PRAAx] neg (p ≐ q)) (hq' : Γ ⊢[PRAAx] signBit q p ≐ zero)
    (hk : Γ ⊢[PRAAx] le one k) (hF : Γ ⊢[PRAAx] le one F)
    (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F)) :
    let Q := pw p k
    ∃ x Cw : PTm n,
      let α := splitSpeed p k F R S q x
      Γ ⊢[PRAAx] lt x p ⋏ coeffMul Q F R S (coeffUnit Q F R S) α ≐ α ⋏
        coeffMul Q F R S α α ≐ coeffScale Q F (pred Q) (coeffScalar Q F R S q) ⋏
        α ≐ coeffAdd Q F (coeffScale Q F x (coeffUnit Q F R S)) (coeffScale Q F p Cw) := by
  intro Q
  obtain ⟨x, hx⟩ := root_of_residue hp hq op oq h3q ne hq'
  have unit : Γ ⊢[PRAAx] neg (rem q p ≐ zero) :=
    .impI (ne.wk.impE (prime_dvd_prime_eq hp.wk hq.wk Prf.hyp0))
  obtain ⟨Cw, h⟩ := split_speed p k F R S q x hp hk hF hR h2 unit hx.andE₂
  exact ⟨x, Cw, .andI hx.andE₁ h⟩

#print axioms split_speed
#print axioms split_speed_of_residue

end LeanProofs.IPRA.Algebra.FiniteSeries
