import IPRADerivations.Algebra.FiniteSeries.HenselRootsAndUnits
import IPRADerivations.Algebra.FiniteSeries.TranslatedEmbedding
import IPRADerivations.Algebra.FiniteSeries.MonicUnitAction
import IPRADerivations.Algebra.FiniteSeries.TowerRoot
import IPRADerivations.Algebra.FiniteSeries.PrimeScalar
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.PrimePowerInverse

/-! # A square root of `−δ` in the translated extension of a weighted packet

The translated extension of the weighted packet `X^D = p·u` modulo `q = p^k`
is the packet of degree `2D` with generator `Y` and `X = Y² + δ`
(`TranslatedEmbedding`). In it `Y² = −δ + X`, and `X` is nilpotent because
`X^D = p·u`. When `2` and `δ` are invertible modulo `p` and `u` is invertible
modulo `q`, the square-root lift `parameter_square_root` from `Y` gives an
exact `α` with `α² = −δ`, normalized and congruent to `Y` modulo `X`
(`translated_speed`). This is the speed of the inert tests, in the extension
for which `translation_split_linear` supplies the split coefficient maps; it
holds for every such prime power and every `δ`, with no search. For a prime
`p` not dividing `2δ` the two inverses are computed (`translated_speed_prime`). -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Algebra.FiniteAlgebra.MonicBasis (basis subst_basis)
open LeanProofs.IPRA.Algebra.FiniteAlgebra (doubled_degree)
open MonicCoefficients (monic_unit_action translatedRelation translatedParameter translated_relation_lt
  translated_parameter_power)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic (primePowerInverse prime_power_inverse)

variable [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
  {n : ℕ} {Γ : List (Fm PTm n)}

omit [MonicCoefficients] [CoordinateCoefficients] in
/-- Two scalars whose product is one modulo `q` give inverse scalar vectors. -/
theorem scalar_units_inverse (q F R S u v : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (huv : Γ ⊢[PRAAx] rem (u * v) q ≐ one) :
    Γ ⊢[PRAAx] coeffMul q F R S (coeffScale q F u (coeffUnit q F R S))
      (coeffScale q F v (coeffUnit q F R S)) ≐ coeffUnit q F R S := by
  have pos := le_trans Common.one_le_two hq
  refine (coeff_scalar_left q F R S u _ _ pos).eqTrans ?_
  refine (scalar_right_congr q F u (coeff_scalar_right q F R S v _ _ pos hF)).eqTrans ?_
  refine (scale_mul q F u v _ pos).eqTrans ?_
  refine (scalar_right_congr q F (u * v) (unit_square q F R S hq hF hR)).eqTrans ?_
  refine (coeff_scale_rem q F (u * v) _ pos).eqTrans ?_
  exact (coeff_scale_congr_scalar q F _ huv).eqTrans (coeff_unit_one q F R S hq hF hR)

/-- The speed of the translated extension: the square-root iterate started at the generator. -/
def translatedSpeed (p k D S u δ dinv inv2 : PTm n) : PTm n :=
  let q := pw p k
  let F := two * D
  let R := translatedRelation q p D u δ
  let Y := basis q F one
  nthRootIter q F R S (coeffNeg q F (coeffScalar q F R S δ)) two Y
    (coeffScale q F inv2 (coeffNeg q F (coeffScale q F dinv Y))) (D * k)

/-- In the translated extension there is a normalized `α` with `α² = −δ` and `α ≡ Y` modulo `X`. -/
theorem translated_speed (p k D S u v δ dinv inv2 : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hq : Γ ⊢[PRAAx] le two (pw p k)) (hD : Γ ⊢[PRAAx] le one D)
    (huv : Γ ⊢[PRAAx] rem (u * v) (pw p k) ≐ one)
    (h2 : Γ ⊢[PRAAx] rem (two * inv2) p ≐ one)
    (hδ : Γ ⊢[PRAAx] rem (δ * dinv) p ≐ one) :
    let q := pw p k
    let F := two * D
    let R := translatedRelation q p D u δ
    let α := translatedSpeed p k D S u δ dinv inv2
    ∃ Cw : PTm n, Γ ⊢[PRAAx] coeffMul q F R S (coeffUnit q F R S) α ≐ α ⋏
      coeffMul q F R S α α ≐ coeffScale q F (pred q) (coeffScalar q F R S δ) ⋏
      α ≐ coeffAdd q F (basis q F one) (coeffMul q F R S (translatedParameter q p D S u δ) Cw) := by
  intro q F R α
  letI : UnitalCoefficients := ⟨fun q F R S A hq hF hR => monic_unit_action q F R S A hq hF hR⟩
  let unit := coeffUnit q F R S
  let Y := basis q F one
  let X := translatedParameter q p D S u δ
  let U0 := coeffScale q F u unit
  let V0 := coeffScale q F v unit
  let sδ := coeffScalar q F R S δ
  let C := coeffNeg q F sδ
  let t0 := coeffNeg q F (coeffScale q F dinv Y)
  let bδ := coeffMul q F R S (coeffPower q F R S X (pred D))
    (coeffMul q F R S V0 (coeffNeg q F (coeffScale q F (quo (δ * dinv) p) unit)))
  let b0 := coeffAdd q F bδ (coeffScale q F dinv unit)
  have pos := le_trans Common.one_le_two hq
  have hF2 : Γ ⊢[PRAAx] le two F := doubled_degree D hD
  have hF1 := le_trans Common.one_le_two hF2
  have hR : Γ ⊢[PRAAx] lt R (pw q F) := translated_relation_lt q p D u δ pos
  have hY : Γ ⊢[PRAAx] coeffScale q F one Y ≐ Y := generator_reduced q F R S hq hF2 hR
  have hXe : Γ ⊢[PRAAx] coeffPower q F R S X D ≐ coeffScale q F p U0 :=
    translated_parameter_power q p D S u δ hq hD
  have hUV : Γ ⊢[PRAAx] coeffMul q F R S U0 V0 ≐ unit := scalar_units_inverse q F R S u v hq hF1 hR huv
  have hsc : Γ ⊢[PRAAx] coeffScale q F one sδ ≐ sδ := coeff_scale_one_scale q F δ unit pos
  have hYY : Γ ⊢[PRAAx] coeffScale q F one (coeffMul q F R S Y Y) ≐ coeffMul q F R S Y Y :=
    one_product q F R S Y Y pos
  have hP2 : Γ ⊢[PRAAx] coeffPower q F R S Y two ≐ coeffMul q F R S Y Y :=
    coeff_power_two_eq_mul q F R S Y hq hF1 hR hY
  -- X = Y·Y + δ
  have hXdef : Γ ⊢[PRAAx] X ≐ coeffAdd q F (coeffMul q F R S Y Y) sδ := sum_congr q F hP2 (.eqRefl sδ)
  have hX : Γ ⊢[PRAAx] coeffScale q F one X ≐ X :=
    (scalar_right_congr q F one hXdef).eqTrans
      ((coeff_scale_one_add q F _ _ pos hYY hsc).eqTrans hXdef.eqSymm)
  have hC : Γ ⊢[PRAAx] coeffScale q F one C ≐ C := coeff_neg_red q F sδ pos
  have hXunit : Γ ⊢[PRAAx] coeffMul q F R S X unit ≐ X := coeff_mul_unit_of_red q F R S X hq hF1 hR hX
  -- Y·Y − (−δ) = X·1
  have hw0_sq : Γ ⊢[PRAAx] coeffSub q F (coeffMul q F R S Y Y) C ≐ coeffMul q F R S X unit := by
    refine Prf.eqTrans ?_ hXunit.eqSymm
    refine Prf.eqTrans ?_ hXdef.eqSymm
    exact sum_congr q F (.eqRefl _) (coeff_neg_neg_of_red q F sδ pos hsc)
  -- Y·Y = X − δ
  have hYYX : Γ ⊢[PRAAx] coeffMul q F R S Y Y ≐ coeffSub q F X sδ :=
    ((coeffSub_congr q F hXdef (.eqRefl sδ)).eqTrans
      (coeff_add_sub_cancel_of_red q F _ _ pos hYY hsc)).eqSymm
  have hYt : Γ ⊢[PRAAx] coeffMul q F R S Y t0 ≐
      coeffNeg q F (coeffScale q F dinv (coeffMul q F R S Y Y)) :=
    (coeff_mul_neg_right q F R S Y _ pos hF1).eqTrans
      (coeffNeg_congr q F (coeff_scalar_right q F R S dinv Y Y pos hF1))
  -- 1 − Y·t0 = 1 + dinv·(Y·Y)
  have step1 : Γ ⊢[PRAAx] coeffSub q F unit (coeffMul q F R S Y t0) ≐
      coeffAdd q F unit (coeffScale q F dinv (coeffMul q F R S Y Y)) :=
    (coeffSub_congr q F (.eqRefl unit) hYt).eqTrans
      (sum_congr q F (.eqRefl unit)
        (coeff_neg_neg_of_red q F _ pos (coeff_scale_one_scale q F dinv _ pos)))
  -- dinv·(Y·Y) = dinv·X − (δ·dinv)·1
  have step2 : Γ ⊢[PRAAx] coeffScale q F dinv (coeffMul q F R S Y Y) ≐
      coeffAdd q F (coeffScale q F dinv X) (coeffNeg q F (coeffScale q F (δ * dinv) unit)) := by
    refine (scalar_right_congr q F dinv hYYX).eqTrans ?_
    refine (scalar_sum_vec q F dinv X _ pos).eqTrans (sum_congr q F (.eqRefl _) ?_)
    change Γ ⊢[PRAAx] coeffScale q F dinv (coeffScale q F (pred q) (coeffScale q F δ unit)) ≐
      coeffScale q F (pred q) (coeffScale q F (δ * dinv) unit)
    refine (scale_mul q F dinv (pred q) _ pos).eqTrans ?_
    refine (scale_mul q F (dinv * pred q) δ unit pos).eqTrans ?_
    refine Prf.eqTrans ?_ (scale_mul q F (pred q) (δ * dinv) unit pos).eqSymm
    exact coeff_scale_congr_scalar q F unit (by ipra_ring)
  have hbδ : Γ ⊢[PRAAx] coeffSub q F unit (coeffScale q F (δ * dinv) unit) ≐ coeffMul q F R S X bδ :=
    unit_sub_scale_mul_of_param_rem_one q F R S p X D U0 V0 δ dinv hp hq hF1 hR hD hXe hUV hδ
  have hdX : Γ ⊢[PRAAx] coeffScale q F dinv X ≐ coeffMul q F R S X (coeffScale q F dinv unit) :=
    ((coeff_scalar_right q F R S dinv X unit pos hF1).eqTrans (scalar_right_congr q F dinv hXunit)).eqSymm
  have ht0 : Γ ⊢[PRAAx] coeffSub q F unit (coeffMul q F R S Y t0) ≐ coeffMul q F R S X b0 := by
    refine step1.eqTrans ((sum_congr q F (.eqRefl unit) step2).eqTrans ?_)
    refine (sum_congr q F (.eqRefl unit) (add_comm_vec q F _ _)).eqTrans ?_
    refine (add_assoc_vec q F unit _ _ pos).eqSymm.eqTrans ?_
    refine (sum_congr q F hbδ hdX).eqTrans ?_
    exact (mul_add_vec q F R S X bδ _ pos).eqSymm
  have hLift := parameter_square_root p k F R S X D U0 V0 C inv2 Y t0 unit b0
    hp hq hF1 hR hD hX hXe hUV hC h2 hY hw0_sq ht0
  refine ⟨_, .andI ?_ (.andI hLift.andE₂.andE₂.andE₁ hLift.andE₂.andE₂.andE₂.andE₂)⟩
  exact coeff_unit_mul_of_red q F R S _ hq hF1 hR hLift.andE₁

omit [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients] in
/-- The computed inverse of a nonzero residue modulo a prime, as a right factor. -/
theorem prime_inverse_rem (p b : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hb : Γ ⊢[PRAAx] neg (rem b p ≐ zero)) :
    Γ ⊢[PRAAx] rem (b * primePowerInverse p one b) p ≐ one :=
  (congrAp2 remF (mul_comm b (primePowerInverse p one b)) (pw_one p).eqSymm).eqTrans
    (prime_power_inverse p one b hp (le_refl one) hb)

/-- The speed at a prime not dividing `2δ`, with computed inverses of `2` and `δ`. -/
theorem translated_speed_prime (p k D S u v δ : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le one k) (hD : Γ ⊢[PRAAx] le one D)
    (huv : Γ ⊢[PRAAx] rem (u * v) (pw p k) ≐ one)
    (h2 : Γ ⊢[PRAAx] neg (rem two p ≐ zero))
    (hδ : Γ ⊢[PRAAx] neg (rem δ p ≐ zero)) :
    let q := pw p k
    let F := two * D
    let R := translatedRelation q p D u δ
    let α := translatedSpeed p k D S u δ (primePowerInverse p one δ) (primePowerInverse p one two)
    ∃ Cw : PTm n, Γ ⊢[PRAAx] coeffMul q F R S (coeffUnit q F R S) α ≐ α ⋏
      coeffMul q F R S α α ≐ coeffScale q F (pred q) (coeffScalar q F R S δ) ⋏
      α ≐ coeffAdd q F (basis q F one) (coeffMul q F R S (translatedParameter q p D S u δ) Cw) :=
  translated_speed p k D S u v δ (primePowerInverse p one δ) (primePowerInverse p one two)
    hp.andE₁ (le_trans hp.andE₁ (le_base_pw hk)) hD huv
    (prime_inverse_rem p two hp h2) (prime_inverse_rem p δ hp hδ)

#print axioms scalar_units_inverse
#print axioms translated_speed_prime
#print axioms translated_speed

end LeanProofs.IPRA.Algebra.FiniteSeries
