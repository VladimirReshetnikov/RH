import IPRADerivations.Algebra.FiniteSeries.TowerModuleBasis
import IPRADerivations.Algebra.FiniteSeries.ExponentialMap
import IPRADerivations.Algebra.FiniteSeries.CharFrobenius
import IPRADerivations.Algebra.FiniteSeries.PacketUnitLift
import IPRADerivations.Core.Gcd

/-! # Tower Power Basis, P-adic Evaluation Lift, and Monic Presentation Isomorphism

Constructs the generic tower power-basis machinery in iPRA (with zero `GRH` file imports and
no rational canonical-equality axioms), formalizing Proposition `fr:prop:monic` modulo `p` together with a
constructive Hensel/`p`-adic coefficient-algebra isomorphism between monic presentations modulo `p^k`:

1. **Section 1 (`TowerFrobeniusGeneration`)**:
   Iterated Frobenius fixes `w = φ(basis)^(p^m)` modulo `p` (`coeff_power_iter_fix`,
   `tower_frob_image_pow_self`, `tower_frob_root_pow_self`), kills the nilpotent parameter part
   `z` of `γ = w + z` (`tower_frobenius_gamma_pow`), recovers `z = γ - γ^(p^e)`
   (`tower_frobenius_recover_X`), specializes to the residue tower `𝒜̄ = (ℤ/p)[y]/(f₀(y)^D)`
   (`tower_frobenius_gen_from_field`), and transports both identities through arbitrary mod-`p`
   homomorphisms (`coeff_map_sub_of_hom`, `tower_frobenius_lift_mod_p`).
2. **Section 2 (`PadicEvalLift`)**:
   For any evaluation map `Φ(A) = packedEval q F r s X F A` with `p^k ∣ q` and `q ∣ p^k` equipped
   with a mod-`p` approximate inverse `(Ψ₀, z₀)`, proves vector linearity helpers
   (`packed_eval_zero_vec`, `packed_eval_add_vec`, `packed_eval_scale_vec`,
   `packed_eval_scale_one`, `packed_eval_sub_vec`), `p`-adic divisibility cancellation
   (`scale_p_sub_zero_of_scale_p_eq`, `scale_p_zero_of_scale_pow_zero`), the constructive `p`-adic
   digit lift (`padicLiftState`, `padicLift`, `padicLiftBody`, `padic_lift_spec`), and injectivity
   modulo `p^k` (`padic_eval_injective`, `padic_eval_eq_of_eval_eq`,
   `padic_kernel_zero_of_left_inv`).
3. **Section 3 (`MonicPresentationIso`)**:
   Constructs both directions of the ring isomorphism `coeffHom` between two monic presentations of
   modulus `q` (`p^k ∣ q`, `q ∣ p^k`) and width `F` (`monic_presentation_forward_hom`,
   `monic_presentation_backward_hom`, `monic_presentation_iso`), specializes to tower packets
   retaining distinguished generators `(W_alt, X_alt)` (`tower_monic_presentation_iso`), and
   transports `jetExponential` in both directions (`tower_monic_presentation_exponential_transport`).
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.Foundations.CrtCoprime (remdvd)
open LeanProofs.IPRA.Algebra.FiniteAlgebra (quotientVector subst_quotientVector)
open LeanProofs.IPRA.Algebra.FiniteAlgebra.MonicBasis (basis subst_basis)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic (scalarVector subst_scalarVector scalar_vector_at)
open LeanProofs.IPRA.DiophantineNumberTheory.ModularCertificate (rem_add_congr)
open LeanProofs.IPRA.Foundations.ChineseRemainder (rem_mul_congr_both)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthResidueAdd
  (sumVector subst_sumVector sum_vector_at)
open LeanProofs.IPRA.Combinatorics.LegendreFact (pw_dvd_pw)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_of_eq' dvd_mul' eq_of_dvd' dvd_self')
open MonicCoefficients (monic_unit_action monic_eval_hom generator_power)

/-! ## Section 1: Frobenius Generation of `w` and `X` in `𝒜̄` (`fr:prop:monic` mod `p`) -/

section TowerFrobeniusGeneration

variable [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
  {n : ℕ} {Γ : List (Fm PTm n)}

omit [ModularCoefficients] in
/-- If `X^m = 1 • X` in a monic coefficient algebra, then `X^(m^j) = 1 • X` for every `j`. -/
theorem coeff_power_iter_fix (q F R S X m j : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hm : Γ ⊢[PRAAx] coeffPower q F R S X m ≐ coeffScale q F one X) :
    Γ ⊢[PRAAx] coeffPower q F R S X (pw m j) ≐ coeffScale q F one X := by
  ipra_induct j using [subst_coeffPower, subst_coeffScale, pw]
  · refine (coeff_power_congr q F R S (.eqRefl X) (pw_zero m)).eqTrans ?_
    refine (coeff_power_succ q F R S X zero).eqTrans ?_
    exact (mul_pair_congr q F R S (coeff_power_zero q F R S X) (.eqRefl X)).eqTrans
      (monic_unit_action q F R S X hq hF hR)
  · ipra_step [ih] with [hq, hF, hR, hm] using [subst_coeffPower, subst_coeffScale, pw]
    refine (coeff_power_congr _ _ _ _ (.eqRefl _) (pw_succ _ _)).eqTrans ?_
    refine (coeff_power_mul _ _ _ _ _ _ _ hq hF hR).eqTrans ?_
    refine (coeff_power_congr _ _ _ _ ih (.eqRefl _)).eqTrans ?_
    exact (coeff_power_normalize _ _ _ _ _ _ hq hF hR).eqTrans hm

/-- Transporting `basis^(p^m) = basis` across any homomorphism `φ` to `(p, F, rD, T)` yields
`w^(p^(m * s)) = 1 • w` for `w = φ(basis)`. -/
theorem tower_frob_image_pow_self (φ : PTm 2) (p a r0 S0 F rD T x w m s : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (ha : Γ ⊢[PRAAx] le two a) (hr0 : Γ ⊢[PRAAx] lt r0 (pw p a))
    (hF : Γ ⊢[PRAAx] le one F) (hrD : Γ ⊢[PRAAx] lt rD (pw p F))
    (hom : Γ ⊢[PRAAx] coeffHom φ p a r0 S0 p F rD T x)
    (hw : Γ ⊢[PRAAx] inst2 φ (basis p a one) x ≐ w)
    (hFrob : Γ ⊢[PRAAx] coeffPower p a r0 S0 (basis p a one) (pw p m) ≐ basis p a one) :
    Γ ⊢[PRAAx] coeffPower p F rD T w (pw p (m * s)) ≐ coeffScale p F one w := by
  letI : UnitalCoefficients := ⟨fun q F R S A hq hF hR => monic_unit_action q F R S A hq hF hR⟩
  have ha1 := le_trans Common.one_le_two ha
  have h1 := coeff_map_power φ p a r0 S0 p F rD T x (basis p a one) (pw p m) hom
  have hfix_src : Γ ⊢[PRAAx] coeffPower p F rD T w (pw p m) ≐ w :=
    (coeff_power_congr p F rD T hw.eqSymm (.eqRefl _)).eqTrans
      (h1.eqSymm.eqTrans ((congrInst2 φ hFrob (.eqRefl x)).eqTrans hw))
  have hred_w : Γ ⊢[PRAAx] coeffScale p F one w ≐ w := by
    have hgp1 : Γ ⊢[PRAAx] coeffPower p a r0 S0 (basis p a one) one ≐ basis p a one :=
      generator_power p a r0 S0 one hp ha hr0 ha
    have hbas : Γ ⊢[PRAAx] coeffScale p a one (basis p a one) ≐ basis p a one :=
      (scalar_right_congr p a one hgp1.eqSymm).eqTrans
        ((one_fixes_power p a r0 S0 (basis p a one) one hp ha1 hr0).eqTrans hgp1)
    have himg := coeff_map_scale_of_hom φ p a r0 S0 p F rD T x one (basis p a one)
      hp ha1 hr0 hp hF hrD hom
    exact (scalar_right_congr p F one hw.eqSymm).eqTrans
      (himg.eqSymm.eqTrans ((congrInst2 φ hbas (.eqRefl x)).eqTrans hw))
  have hm_eq := coeff_power_iter_fix p F rD T w (pw p m) s hp hF hrD
    (hfix_src.eqTrans hred_w.eqSymm)
  exact (power_exponent_congr p F rD T w (pw_pow p m s)).eqSymm.eqTrans hm_eq

omit [ModularCoefficients] in
/-- In a residue tower packet `(p, F, rD, T)`, if `w = Y^(p^m)` satisfies `w^(p^m) = 1 • w`,
then `w^(p^(m * s)) = 1 • w` for every `s`. -/
theorem tower_frob_root_pow_self (p F rD T m s : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hF : Γ ⊢[PRAAx] le one F) (hrD : Γ ⊢[PRAAx] lt rD (pw p F))
    (hfix : Γ ⊢[PRAAx] coeffPower p F rD T (coeffPower p F rD T (basis p F one) (pw p m)) (pw p m) ≐
      coeffScale p F one (coeffPower p F rD T (basis p F one) (pw p m))) :
    let w := coeffPower p F rD T (basis p F one) (pw p m)
    Γ ⊢[PRAAx] coeffPower p F rD T w (pw p (m * s)) ≐ coeffScale p F one w := by
  intro w
  exact (power_exponent_congr p F rD T w (pw_pow p m s)).eqSymm.eqTrans
    (coeff_power_iter_fix p F rD T w (pw p m) s hp hF hrD hfix)

omit [MonicCoefficients] [CoordinateCoefficients] in
/-- Over prime `p`, if `w^(p^e) = 1 • w` and `z^(p^e) = 0`, then `γ = w + z` satisfies
`γ^(p^e) = 1 • w` by characteristic-`p` Frobenius additivity. -/
theorem tower_frobenius_gamma_pow (p F rD T w z e : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F) (hrD : Γ ⊢[PRAAx] lt rD (pw p F))
    (hw : Γ ⊢[PRAAx] coeffPower p F rD T w (pw p e) ≐ coeffScale p F one w)
    (hz : Γ ⊢[PRAAx] coeffPower p F rD T z (pw p e) ≐ coeffZero p F) :
    let γ := coeffAdd p F w z
    Γ ⊢[PRAAx] coeffPower p F rD T γ (pw p e) ≐ coeffScale p F one w := by
  intro γ
  have pos := le_trans Common.one_le_two hp.andE₁
  have hf := frobenius_add p F rD T w z e hp hF hrD
  have hs := sum_congr p F hw hz
  exact hf.eqTrans (hs.eqTrans (coeff_add_zero_of_red p F (coeffScale p F one w) pos
    (coeff_scale_one_scale p F one w pos)))

omit [MonicCoefficients] [CoordinateCoefficients] in
/-- Recovering the nilpotent generator `z` from `γ = w + z` modulo `p` via Frobenius:
`γ - γ^(p^e) = z`. -/
theorem tower_frobenius_recover_X (p F rD T w z e : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F) (hrD : Γ ⊢[PRAAx] lt rD (pw p F))
    (hw_red : Γ ⊢[PRAAx] coeffScale p F one w ≐ w)
    (hz_red : Γ ⊢[PRAAx] coeffScale p F one z ≐ z)
    (hw : Γ ⊢[PRAAx] coeffPower p F rD T w (pw p e) ≐ coeffScale p F one w)
    (hz : Γ ⊢[PRAAx] coeffPower p F rD T z (pw p e) ≐ coeffZero p F) :
    let γ := coeffAdd p F w z
    Γ ⊢[PRAAx] coeffSub p F γ (coeffPower p F rD T γ (pw p e)) ≐ z := by
  intro γ
  have pos := le_trans Common.one_le_two hp.andE₁
  have hgp := (tower_frobenius_gamma_pow p F rD T w z e hp hF hrD hw hz).eqTrans hw_red
  refine (coeffSub_congr p F (.eqRefl γ) hgp).eqTrans ?_
  refine (coeffSub_congr p F (add_comm_vec p F w z) (.eqRefl w)).eqTrans ?_
  exact coeff_add_sub_cancel_of_red p F z w pos hz_red hw_red

/-- In a residue tower packet `𝒜̄ = (ℤ/p)[y]/(f₀(y)^D)` receiving `w` from `(ℤ/p)[y₀]/(f₀)`
and carrying nilpotent `z` with `z^D = 0`, taking `p^(m * s) ≥ D` ensures that `γ = w + z`
generates both `w = γ^(p^(m * s))` and `z = γ - γ^(p^(m * s))`. -/
theorem tower_frobenius_gen_from_field (φ : PTm 2) (p a r0 S0 F rD T x w z m s D : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (ha : Γ ⊢[PRAAx] le two a) (hr0 : Γ ⊢[PRAAx] lt r0 (pw p a))
    (hF : Γ ⊢[PRAAx] le one F) (hrD : Γ ⊢[PRAAx] lt rD (pw p F))
    (hD : Γ ⊢[PRAAx] le D (pw p (m * s)))
    (hom : Γ ⊢[PRAAx] coeffHom φ p a r0 S0 p F rD T x)
    (hw : Γ ⊢[PRAAx] inst2 φ (basis p a one) x ≐ w)
    (hFrob : Γ ⊢[PRAAx] coeffPower p a r0 S0 (basis p a one) (pw p m) ≐ basis p a one)
    (hz_red : Γ ⊢[PRAAx] coeffScale p F one z ≐ z)
    (hz_nil : Γ ⊢[PRAAx] coeffPower p F rD T z D ≐ coeffZero p F) :
    let γ := coeffAdd p F w z
    Γ ⊢[PRAAx] coeffPower p F rD T γ (pw p (m * s)) ≐ w ⋏
      coeffSub p F γ (coeffPower p F rD T γ (pw p (m * s))) ≐ z := by
  intro γ
  letI : UnitalCoefficients := ⟨fun q F R S A hq hF hR => monic_unit_action q F R S A hq hF hR⟩
  have h2 := hp.andE₁
  have ha1 := le_trans Common.one_le_two ha
  have hw_red : Γ ⊢[PRAAx] coeffScale p F one w ≐ w := by
    have hgp1 : Γ ⊢[PRAAx] coeffPower p a r0 S0 (basis p a one) one ≐ basis p a one :=
      generator_power p a r0 S0 one h2 ha hr0 ha
    have hbas : Γ ⊢[PRAAx] coeffScale p a one (basis p a one) ≐ basis p a one :=
      (scalar_right_congr p a one hgp1.eqSymm).eqTrans
        ((one_fixes_power p a r0 S0 (basis p a one) one h2 ha1 hr0).eqTrans hgp1)
    have himg := coeff_map_scale_of_hom φ p a r0 S0 p F rD T x one (basis p a one)
      h2 ha1 hr0 h2 hF hrD hom
    exact (scalar_right_congr p F one hw.eqSymm).eqTrans
      (himg.eqSymm.eqTrans ((congrInst2 φ hbas (.eqRefl x)).eqTrans hw))
  have hw_pow := tower_frob_image_pow_self φ p a r0 S0 F rD T x w m s
    h2 ha hr0 hF hrD hom hw hFrob
  have hz_pow := coeff_power_zero_of_le p F rD T z D (pw p (m * s)) h2 hF hrD hz_nil hD
  refine .andI ((tower_frobenius_gamma_pow p F rD T w z (m * s) hp hF hrD hw_pow hz_pow).eqTrans hw_red) ?_
  exact tower_frobenius_recover_X p F rD T w z (m * s) hp hF hrD hw_red hz_red hw_pow hz_pow

/-- A coefficient homomorphism `ψ` from modulus `q` to modulus `p ∣ q` preserves `coeffSub`. -/
theorem coeff_map_sub_of_hom (ψ : PTm 2) (p q F R S G r T x A B : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hq : Γ ⊢[PRAAx] le two q) (hd : Γ ⊢[PRAAx] dvd p q)
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] le one G) (hr : Γ ⊢[PRAAx] lt r (pw p G))
    (hom : Γ ⊢[PRAAx] coeffHom ψ q F R S p G r T x) :
    Γ ⊢[PRAAx] inst2 ψ (coeffSub q F A B) x ≐ coeffSub p G (inst2 ψ A x) (inst2 ψ B x) := by
  letI : UnitalCoefficients := ⟨fun q F R S A hq hF hR => monic_unit_action q F R S A hq hF hR⟩
  have posp := le_trans Common.one_le_two hp
  have posq := le_trans Common.one_le_two hq
  have hadd := coeff_map_add ψ q F R S p G r T x A (coeffNeg q F B) hom
  have hsc := coeff_map_scale_of_hom ψ q F R S p G r T x (pred q) B hq hF hR hp hG hr hom
  have hrem := pred_rem_of_dvd p q posp posq hd
  have hmod : Γ ⊢[PRAAx] coeffScale p G (pred q) (inst2 ψ B x) ≐
      coeffScale p G (pred p) (inst2 ψ B x) :=
    (coeff_scale_rem p G (pred q) _ posp).eqTrans (coeff_scale_congr_scalar p G _ hrem)
  exact hadd.eqTrans (sum_congr p G (.eqRefl _) (hsc.eqTrans hmod))

/-- Lifting Frobenius generation through any mod-`p` homomorphism `ψ` (`p ∣ q`): any lift `γ_q`
with `ψ(γ_q) = w + z` recovers `ψ(γ_q^(p^e)) = w` and `ψ(γ_q - γ_q^(p^e)) = z`. -/
theorem tower_frobenius_lift_mod_p (ψ : PTm 2) (p q F R S rD T y γ_q w z e : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two q) (hd : Γ ⊢[PRAAx] dvd p q)
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) (hrD : Γ ⊢[PRAAx] lt rD (pw p F))
    (hom : Γ ⊢[PRAAx] coeffHom ψ q F R S p F rD T y)
    (hγ : Γ ⊢[PRAAx] inst2 ψ γ_q y ≐ coeffAdd p F w z)
    (hw_red : Γ ⊢[PRAAx] coeffScale p F one w ≐ w)
    (hz_red : Γ ⊢[PRAAx] coeffScale p F one z ≐ z)
    (hw : Γ ⊢[PRAAx] coeffPower p F rD T w (pw p e) ≐ coeffScale p F one w)
    (hz : Γ ⊢[PRAAx] coeffPower p F rD T z (pw p e) ≐ coeffZero p F) :
    Γ ⊢[PRAAx]
      inst2 ψ (coeffPower q F R S γ_q (pw p e)) y ≐ w ⋏
      inst2 ψ (coeffSub q F γ_q (coeffPower q F R S γ_q (pw p e))) y ≐ z := by
  have hpow := (coeff_map_power ψ q F R S p F rD T y γ_q (pw p e) hom).eqTrans
    ((coeff_power_congr p F rD T hγ (.eqRefl _)).eqTrans
      ((tower_frobenius_gamma_pow p F rD T w z e hp hF hrD hw hz).eqTrans hw_red))
  refine .andI hpow ?_
  have hsub := coeff_map_sub_of_hom ψ p q F R S F rD T y γ_q (coeffPower q F R S γ_q (pw p e))
    hp.andE₁ hq hd hF hR hF hrD hom
  exact hsub.eqTrans ((coeffSub_congr p F hγ hpow).eqTrans
    ((coeffSub_congr p F (add_comm_vec p F w z) (.eqRefl w)).eqTrans
      (coeff_add_sub_cancel_of_red p F z w (le_trans Common.one_le_two hp.andE₁) hz_red hw_red)))

end TowerFrobeniusGeneration

/-! ## Section 2: General `p`-adic Evaluation Lift Modulo `q` (`p^k ∣ q` and `q ∣ p^k`) -/

section PadicEvalLift

variable [Coefficients] [ModularCoefficients] [CoordinateCoefficients]
  {n : ℕ} {Γ : List (Fm PTm n)}

private theorem zero_entry_at_coord (q F i : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hi : Γ ⊢[PRAAx] lt i F) :
    Γ ⊢[PRAAx] entry (coeffZero q F) i ≐ zero := by
  have hz := entry_congr (coeff_scale_zero q F (coeffZero q F) hq).eqSymm (.eqRefl i)
  rw [CoordinateCoefficients.coordinate_scale] at hz
  exact hz.eqTrans ((scalar_vector_at q F zero (coeffZero q F) i hi).eqTrans
    ((congrAp2 remF (zero_mul _) (.eqRefl q)).eqTrans (rem_zero q)))

/-- `packedEval` sends `coeffZero q F` to `coeffZero q F`. -/
theorem packed_eval_zero_vec (q F r s X : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] packedEval q F r s X F (coeffZero q F) ≐ coeffZero q F := by
  refine packed_eval_zero q F r s X F (coeffZero q F) hq ?_
  ipra_enter [hi] with [hq] using [subst_coeffZero, subst_entry]
  exact zero_entry_at_coord (Syn.shift q) (Syn.shift F) (var 0) hq hi

/-- `packedEval` is additive on coefficient vectors modulo `q`. -/
theorem packed_eval_add_vec (q F r s X A B : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] packedEval q F r s X F (coeffAdd q F A B) ≐
      coeffAdd q F (packedEval q F r s X F A) (packedEval q F r s X F B) := by
  refine packed_eval_add q F r s X F A B (coeffAdd q F A B) hq ?_
  ipra_enter [hi] with [hq] using [subst_coeffAdd, subst_entry]
  rw [CoordinateCoefficients.coordinate_add]
  exact sum_vector_at (Syn.shift q) (Syn.shift F) (Syn.shift A) (Syn.shift B) (var 0) hi

/-- `packedEval` commutes with natural scaling `coeffScale q F c` on coefficient vectors. -/
theorem packed_eval_scale_vec (q F r s X c A : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] packedEval q F r s X F (coeffScale q F c A) ≐
      coeffScale q F c (packedEval q F r s X F A) := by
  refine packed_eval_scale q F r s X F c A (coeffScale q F c A) hq ?_
  ipra_enter [hi] with [hq] using [subst_coeffScale, subst_entry]
  rw [CoordinateCoefficients.coordinate_scale]
  exact scalar_vector_at (Syn.shift q) (Syn.shift F) (Syn.shift c) (Syn.shift A) (var 0) hi

/-- `packedEval` ignores outer `1`-normalization on its argument. -/
theorem packed_eval_scale_one (q F r s X A : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] packedEval q F r s X F (coeffScale q F one A) ≐ packedEval q F r s X F A :=
  (packed_eval_scale_vec q F r s X one A hq).eqTrans (monic_eval_reduced q F r s X F A hq)

/-- `packedEval` respects `coeffSub q F A B`. -/
theorem packed_eval_sub_vec (q F r s X A B : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] packedEval q F r s X F (coeffSub q F A B) ≐
      coeffSub q F (packedEval q F r s X F A) (packedEval q F r s X F B) :=
  (packed_eval_add_vec q F r s X A (coeffNeg q F B) hq).eqTrans
    (sum_congr q F (.eqRefl _) (packed_eval_scale_vec q F r s X (pred q) B hq))

/-- If `p ∣ q` and `A ≡ B (mod p)`, then `coeffSub q F A B ≡ 0 (mod p)`. -/
theorem scale_p_sub_zero_of_scale_p_eq (p q F A B : PTm n)
    (hp : Γ ⊢[PRAAx] le one p) (hq : Γ ⊢[PRAAx] le one q) (hd : Γ ⊢[PRAAx] dvd p q)
    (h : Γ ⊢[PRAAx] coeffScale p F one A ≐ coeffScale p F one B) :
    Γ ⊢[PRAAx] coeffScale p F one (coeffSub q F A B) ≐ coeffZero p F := by
  refine scale_one_zero_of_dvd p F (coeffSub q F A B) hp ?_
  ipra_enter [hi] with [hp, hq, hd, h] using
    [subst_coeffSub, subst_coeffAdd, subst_coeffNeg, subst_coeffScale, subst_entry]
  ipra_scope i sh Δ shifting [p, q, F, A, B]
  have hp_pos := Common.pos_of_one_le hp
  have hq_pos := Common.pos_of_one_le hq
  have hAB : Δ ⊢[PRAAx] rem (entry A' i) p' ≐ rem (entry B' i) p' := by
    have hAe : Δ ⊢[PRAAx] entry (coeffScale p' F' one A') i ≐ rem (entry A' i) p' := by
      rw [CoordinateCoefficients.coordinate_scale]
      exact (scalar_vector_at p' F' one A' i hi).eqTrans (congrAp2 remF (one_mul _) (.eqRefl p'))
    have hBe : Δ ⊢[PRAAx] entry (coeffScale p' F' one B') i ≐ rem (entry B' i) p' := by
      rw [CoordinateCoefficients.coordinate_scale]
      exact (scalar_vector_at p' F' one B' i hi).eqTrans (congrAp2 remF (one_mul _) (.eqRefl p'))
    exact hAe.eqSymm.eqTrans ((entry_congr h (.eqRefl i)).eqTrans hBe)
  have hsub_e : Δ ⊢[PRAAx] entry (coeffSub q' F' A' B') i ≐
      rem (entry A' i + rem (pred q' * entry B' i) q') q' := by
    have ha : Δ ⊢[PRAAx] entry (coeffAdd q' F' A' (coeffScale q' F' (pred q') B')) i ≐
        rem (entry A' i + entry (coeffScale q' F' (pred q') B') i) q' := by
      rw [CoordinateCoefficients.coordinate_add]; exact sum_vector_at q' F' A' _ i hi
    have hb : Δ ⊢[PRAAx] entry (coeffScale q' F' (pred q') B') i ≐ rem (pred q' * entry B' i) q' := by
      rw [CoordinateCoefficients.coordinate_scale]; exact scalar_vector_at q' F' (pred q') B' i hi
    exact ha.eqTrans (congrAp2 remF (congrAdd (.eqRefl _) hb) (.eqRefl q'))
  have hrem_drop : Δ ⊢[PRAAx] rem (rem (pred q' * entry B' i) q') p' ≐
      rem (pred p' * entry B' i) p' := by
    have hd1 : Δ ⊢[PRAAx] rem (rem (pred q' * entry B' i) q') p' ≐ rem (pred q' * entry B' i) p' :=
      remdvd hp_pos hq_pos hd
    have hpr : Δ ⊢[PRAAx] rem (pred q') p' ≐ rem (pred p') p' :=
      (pred_rem_of_dvd p' q' hp hq hd).eqTrans
        (Division.div_mod_of_lt hp_pos (Common.pred_lt hp_pos)).andE₂.eqSymm
    exact hd1.eqTrans (rem_mul_congr_both hp_pos hpr (.eqRefl (rem (entry B' i) p')))
  have hsum_mod : Δ ⊢[PRAAx] rem (entry A' i + rem (pred q' * entry B' i) q') p' ≐
      rem (entry B' i + pred p' * entry B' i) p' :=
    rem_add_congr hp_pos hAB hrem_drop
  have hmul_p : Δ ⊢[PRAAx] entry B' i + pred p' * entry B' i ≐ p' * entry B' i :=
    ((by ipra_ring : Δ ⊢[PRAAx] entry B' i + pred p' * entry B' i ≐ succ (pred p') * entry B' i)).eqTrans
      (congrMul hp_pos.eqSymm (.eqRefl _))
  have h0 : Δ ⊢[PRAAx] rem (p' * entry B' i) p' ≐ zero :=
    dvd_mul' hp_pos (entry B' i) (dvd_self' hp_pos)
  exact (congrAp2 remF hsub_e (.eqRefl p')).eqTrans
    ((remdvd hp_pos hq_pos hd).eqTrans
      (hsum_mod.eqTrans ((congrAp2 remF hmul_p (.eqRefl p')).eqTrans h0)))

/-- Divisibility cancellation in `ℤ/q` when `p^k ∣ q`: for `j < k`, `(p^j) • V = 0 (mod q)`
forces `1 • V ≡ 0 (mod p)`. -/
theorem scale_p_zero_of_scale_pow_zero (p q F k j V : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hj : Γ ⊢[PRAAx] lt j k)
    (hq : Γ ⊢[PRAAx] le one q) (hdvd : Γ ⊢[PRAAx] dvd (pw p k) q)
    (h : Γ ⊢[PRAAx] coeffScale q F (pw p j) V ≐ coeffZero q F) :
    Γ ⊢[PRAAx] coeffScale p F one V ≐ coeffZero p F := by
  have hp1 := le_trans Common.one_le_two hp
  refine scale_one_zero_of_dvd p F V hp1 ?_
  ipra_enter [hi] with [hp, hj, hq, hdvd, h] using [subst_coeffScale, subst_coeffZero, subst_entry, pw]
  ipra_scope i sh Δ shifting [p, q, F, k, j, V]
  have hp1' := le_trans Common.one_le_two hp
  have hp_pos' := Common.pos_of_one_le hp1'
  have hq_pos' := Common.pos_of_one_le hq
  have hpk_pos' := Common.pos_of_one_le (pw_one_le hp1' k')
  have hpj_pos' := Common.pos_of_one_le (pw_one_le hp1' j')
  have hq_dvd : Δ ⊢[PRAAx] rem (pw p' j' * entry V' i) q' ≐ zero := by
    have hsc : Δ ⊢[PRAAx] entry (coeffScale q' F' (pw p' j') V') i ≐ rem (pw p' j' * entry V' i) q' := by
      rw [CoordinateCoefficients.coordinate_scale]; exact scalar_vector_at q' F' (pw p' j') V' i hi
    exact hsc.eqSymm.eqTrans ((entry_congr h (.eqRefl i)).eqTrans (zero_entry_at_coord q' F' i hq hi))
  have hpk_dvd : Δ ⊢[PRAAx] dvd (pw p' k') (pw p' j' * entry V' i) :=
    (remdvd hpk_pos' hq_pos' hdvd).eqSymm.eqTrans ((congrAp2 remF hq_dvd (.eqRefl _)).eqTrans (rem_zero _))
  let m := monus k' j'
  have hm1 : Δ ⊢[PRAAx] le one m := Common.one_le_monus_of_lt j' k' hj
  have hk_eq : Δ ⊢[PRAAx] k' ≐ j' + m := eq_add_of_le (le_of_lt hj)
  have hpw_split : Δ ⊢[PRAAx] pw p' k' ≐ pw p' j' * pw p' m :=
    (congrAp2 powF hk_eq (.eqRefl p')).eqTrans (pw_add p' j' m)
  have hfac := eq_of_dvd' hpk_pos' hpk_dvd
  have hmul_eq : Δ ⊢[PRAAx] pw p' j' * entry V' i ≐
      pw p' j' * (pw p' m * quo (pw p' j' * entry V' i) (pw p' k')) :=
    hfac.eqTrans ((congrMul hpw_split (.eqRefl _)).eqTrans (mul_assoc _ _ _))
  have hVi_eq := mul_eq_cancel_at hpj_pos' hmul_eq
  have hpm_dvd : Δ ⊢[PRAAx] dvd p' (pw p' m) :=
    dvd_congr_left (pw_one p') (pw_dvd_pw hp_pos' hm1)
  exact dvd_congr hVi_eq.eqSymm (dvd_mul' hp_pos' (quo (pw p' j' * entry V' i) (pw p' k')) hpm_dvd)

def padicLiftData (p q F r s X z₀ B : PTm n) : PTm n :=
  pairT (pairT (pairT p q) (pairT F r)) (pairT (pairT s X) (pairT z₀ B))
omit [Coefficients] [ModularCoefficients] [CoordinateCoefficients] in
ipra_subst padicLiftData

def padicLiftStart : PTm 1 :=
  let d := var 0
  let pq := fstT (fstT d)
  let Fr := sndT (fstT d)
  let B := sndT (sndT (sndT d))
  pairT (coeffZero (sndT pq) (fstT Fr)) (coeffScale (sndT pq) (fstT Fr) one B)

def padicLiftStep (Ψ₀ : PTm 2) : PTm 3 :=
  let j := var 0
  let st := var 1
  let d := var 2
  let pq := fstT (fstT d)
  let p := fstT pq
  let q := sndT pq
  let Fr := sndT (fstT d)
  let F := fstT Fr
  let r := sndT Fr
  let sX := fstT (sndT d)
  let s := fstT sX
  let X := sndT sX
  let z₀ := fstT (sndT (sndT d))
  let Aj := fstT st
  let Rj := sndT st
  let u := coeffScale q F one (inst2 Ψ₀ Rj z₀)
  let diff := coeffSub q F Rj (packedEval q F r s X F u)
  let A' := coeffAdd q F Aj (coeffScale q F (pw p j) u)
  let R' := coeffScale q F one (quotientVector p F diff)
  pairT A' R'

/-- State `(A_j, R_j)` of the `p`-adic evaluation lift after `j` steps. -/
def padicLiftState (Ψ₀ : PTm 2) (p q F r s X z₀ j B : PTm n) : PTm n :=
  ap2 (rec2 padicLiftStart (padicLiftStep Ψ₀)) j (padicLiftData p q F r s X z₀ B)
omit [Coefficients] [ModularCoefficients] [CoordinateCoefficients] in
ipra_subst padicLiftState [subst_ap2, subst_padicLiftData]

/-- Constructive `p`-adic lift solving `packedEval q F r s X F A = coeffScale q F one B` in `k` steps. -/
def padicLift (Ψ₀ : PTm 2) (p q F r s X z₀ k B : PTm n) : PTm n :=
  fstT (padicLiftState Ψ₀ p q F r s X z₀ k B)
omit [Coefficients] [ModularCoefficients] [CoordinateCoefficients] in
ipra_subst padicLift [subst_fstT, subst_padicLiftState]

/-- Packed 8-tuple of parameters for `padicLiftBody`. -/
def padicLiftParam (p q F r s X z₀ k : PTm n) : PTm n :=
  pairT (pairT (pairT p q) (pairT F r)) (pairT (pairT s X) (pairT z₀ k))
omit [Coefficients] [ModularCoefficients] [CoordinateCoefficients] in
ipra_subst padicLiftParam

/-- `PTm 2` body for `padicLift`: `(B, param) ↦ padicLift Ψ₀ p q F r s X z₀ k B`. -/
def padicLiftBody (Ψ₀ : PTm 2) : PTm 2 :=
  let B := var 0
  let d := var 1
  let pq := fstT (fstT d)
  let Fr := sndT (fstT d)
  let sX := fstT (sndT d)
  let zk := sndT (sndT d)
  padicLift Ψ₀ (fstT pq) (sndT pq) (fstT Fr) (sndT Fr) (fstT sX) (sndT sX) (fstT zk) (sndT zk) B

omit [ModularCoefficients] [CoordinateCoefficients] in
theorem inst2_padicLiftBody (Ψ₀ : PTm 2) (p q F r s X z₀ k B : PTm n) :
    Γ ⊢[PRAAx] inst2 (padicLiftBody Ψ₀) B (padicLiftParam p q F r s X z₀ k) ≐
      padicLift Ψ₀ p q F r s X z₀ k B := by
  ipra_eval [padicLiftBody, padicLiftParam, subst_padicLift]

omit [ModularCoefficients] [CoordinateCoefficients] in
theorem padicLiftState_zero (Ψ₀ : PTm 2) (p q F r s X z₀ B : PTm n) :
    Γ ⊢[PRAAx] padicLiftState Ψ₀ p q F r s X z₀ zero B ≐
      pairT (coeffZero q F) (coeffScale q F one B) := by
  refine (rec2_zero padicLiftStart (padicLiftStep Ψ₀) (padicLiftData p q F r s X z₀ B)).eqTrans ?_
  change Γ ⊢[PRAAx] inst1 padicLiftStart (padicLiftData p q F r s X z₀ B) ≐ _
  ipra_eval [inst1, padicLiftStart, padicLiftData, subst_coeffZero, subst_coeffScale]

omit [ModularCoefficients] [CoordinateCoefficients] in
theorem padicLiftState_succ (Ψ₀ : PTm 2) (p q F r s X z₀ j B : PTm n) :
    let st := padicLiftState Ψ₀ p q F r s X z₀ j B
    let Aj := fstT st
    let Rj := sndT st
    let u := coeffScale q F one (inst2 Ψ₀ Rj z₀)
    let diff := coeffSub q F Rj (packedEval q F r s X F u)
    let A' := coeffAdd q F Aj (coeffScale q F (pw p j) u)
    let R' := coeffScale q F one (quotientVector p F diff)
    Γ ⊢[PRAAx] padicLiftState Ψ₀ p q F r s X z₀ (succ j) B ≐ pairT A' R' := by
  refine (rec2_succ padicLiftStart (padicLiftStep Ψ₀) j (padicLiftData p q F r s X z₀ B)).eqTrans ?_
  change Γ ⊢[PRAAx] inst3 (padicLiftStep Ψ₀) j (padicLiftState Ψ₀ p q F r s X z₀ j B)
    (padicLiftData p q F r s X z₀ B) ≐ _
  unfold padicLiftStep
  rw [inst3]
  simp only [subst_pairT, subst_coeffAdd, subst_coeffSub, subst_coeffScale, subst_packedEval,
    subst_quotientVector, subst_inst2, subst_fstT, subst_sndT, PTm.subst_succ, PTm.subst_zero,
    Syn.subst_var, pw, subst_ap2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.vecHead, Matrix.vecTail]
  unfold padicLiftData
  let d' := pairT (pairT (pairT p q) (pairT F r)) (pairT (pairT s X) (pairT z₀ B))
  have hfst : Γ ⊢[PRAAx] fstT d' ≐ pairT (pairT p q) (pairT F r) := fst_pair _ _
  have hsnd : Γ ⊢[PRAAx] sndT d' ≐ pairT (pairT s X) (pairT z₀ B) := snd_pair _ _
  have hp : Γ ⊢[PRAAx] fstT (fstT (fstT d')) ≐ p :=
    (congrFst (congrFst hfst)).eqTrans ((congrFst (fst_pair (pairT p q) (pairT F r))).eqTrans (fst_pair p q))
  have hq : Γ ⊢[PRAAx] sndT (fstT (fstT d')) ≐ q :=
    (congrSnd (congrFst hfst)).eqTrans ((congrSnd (fst_pair (pairT p q) (pairT F r))).eqTrans (snd_pair p q))
  have hF : Γ ⊢[PRAAx] fstT (sndT (fstT d')) ≐ F :=
    (congrFst (congrSnd hfst)).eqTrans ((congrFst (snd_pair (pairT p q) (pairT F r))).eqTrans (fst_pair F r))
  have hr : Γ ⊢[PRAAx] sndT (sndT (fstT d')) ≐ r :=
    (congrSnd (congrSnd hfst)).eqTrans ((congrSnd (snd_pair (pairT p q) (pairT F r))).eqTrans (snd_pair F r))
  have hs : Γ ⊢[PRAAx] fstT (fstT (sndT d')) ≐ s :=
    (congrFst (congrFst hsnd)).eqTrans ((congrFst (fst_pair (pairT s X) (pairT z₀ B))).eqTrans (fst_pair s X))
  have hX : Γ ⊢[PRAAx] sndT (fstT (sndT d')) ≐ X :=
    (congrSnd (congrFst hsnd)).eqTrans ((congrSnd (fst_pair (pairT s X) (pairT z₀ B))).eqTrans (snd_pair s X))
  have hz : Γ ⊢[PRAAx] fstT (sndT (sndT d')) ≐ z₀ :=
    (congrFst (congrSnd hsnd)).eqTrans ((congrFst (snd_pair (pairT s X) (pairT z₀ B))).eqTrans (fst_pair z₀ B))
  let st := padicLiftState Ψ₀ p q F r s X z₀ j B
  let p' := fstT (fstT (fstT d')); let q' := sndT (fstT (fstT d')); let F' := fstT (sndT (fstT d'))
  let r' := sndT (sndT (fstT d')); let s' := fstT (fstT (sndT d')); let X' := sndT (fstT (sndT d'))
  let z' := fstT (sndT (sndT d'))
  have hu : Γ ⊢[PRAAx] coeffScale q' F' one (inst2 Ψ₀ (sndT st) z') ≐
      coeffScale q F one (inst2 Ψ₀ (sndT st) z₀) := by
    ipra_congr (coeffScale (var 0) (var 1) one (inst2 Ψ₀ (var 2) (var 3)) : PTm 4)
      with [hq, hF, .eqRefl (sndT st), hz] using [subst_coeffScale, subst_inst2]
  have hev : Γ ⊢[PRAAx] packedEval q' F' r' s' X' F' (coeffScale q' F' one (inst2 Ψ₀ (sndT st) z')) ≐
      packedEval q F r s X F (coeffScale q F one (inst2 Ψ₀ (sndT st) z₀)) := by
    ipra_congr (packedEval (var 0) (var 1) (var 2) (var 3) (var 4) (var 1) (var 5) : PTm 6)
      with [hq, hF, hr, hs, hX, hu] using [subst_packedEval]
  have hdiff : Γ ⊢[PRAAx] coeffSub q' F' (sndT st)
        (packedEval q' F' r' s' X' F' (coeffScale q' F' one (inst2 Ψ₀ (sndT st) z'))) ≐
      coeffSub q F (sndT st) (packedEval q F r s X F (coeffScale q F one (inst2 Ψ₀ (sndT st) z₀))) := by
    ipra_congr (coeffSub (var 0) (var 1) (var 2) (var 3) : PTm 4)
      with [hq, hF, .eqRefl (sndT st), hev] using [subst_coeffSub]
  have hA' : Γ ⊢[PRAAx] coeffAdd q' F' (fstT st)
        (coeffScale q' F' (pw p' j) (coeffScale q' F' one (inst2 Ψ₀ (sndT st) z'))) ≐
      coeffAdd q F (fstT st) (coeffScale q F (pw p j) (coeffScale q F one (inst2 Ψ₀ (sndT st) z₀))) := by
    ipra_congr (coeffAdd (var 0) (var 1) (var 2)
        (coeffScale (var 0) (var 1) (pw (var 3) (var 4)) (var 5)) : PTm 6)
      with [hq, hF, .eqRefl (fstT st), hp, .eqRefl j, hu] using [subst_coeffAdd, subst_coeffScale, pw]
  have hqdiff : Γ ⊢[PRAAx] quotientVector p' F' (coeffSub q' F' (sndT st)
        (packedEval q' F' r' s' X' F' (coeffScale q' F' one (inst2 Ψ₀ (sndT st) z')))) ≐
      quotientVector p F (coeffSub q F (sndT st)
        (packedEval q F r s X F (coeffScale q F one (inst2 Ψ₀ (sndT st) z₀)))) := by
    ipra_congr (quotientVector (var 0) (var 1) (var 2) : PTm 3)
      with [hp, hF, hdiff] using [subst_quotientVector]
  have hR' : Γ ⊢[PRAAx] coeffScale q' F' one (quotientVector p' F' (coeffSub q' F' (sndT st)
        (packedEval q' F' r' s' X' F' (coeffScale q' F' one (inst2 Ψ₀ (sndT st) z'))))) ≐
      coeffScale q F one (quotientVector p F (coeffSub q F (sndT st)
        (packedEval q F r s X F (coeffScale q F one (inst2 Ψ₀ (sndT st) z₀))))) := by
    ipra_congr (coeffScale (var 0) (var 1) one (var 2) : PTm 3)
      with [hq, hF, hqdiff] using [subst_coeffScale]
  exact congrPairT hA' hR'

/-- Mod-`p` right inverse property of `Ψ₀` for `packedEval q F r s X F`: for every reduced
vector `R`, `packedEval q F r s X F (inst2 Ψ₀ R z₀) ≡ R (mod p)`. -/
def modPRightInv (Ψ₀ : PTm 2) (p q F r s X z₀ : PTm n) : Fm PTm n :=
  Fm.all (coeffScale (Syn.shift q) (Syn.shift F) one (var 0) ≐ var 0 ⟶
    coeffScale (Syn.shift p) (Syn.shift F) one
      (packedEval (Syn.shift q) (Syn.shift F) (Syn.shift r) (Syn.shift s) (Syn.shift X) (Syn.shift F)
        (inst2 Ψ₀ (var 0) (Syn.shift z₀))) ≐
      coeffScale (Syn.shift p) (Syn.shift F) one (var 0))
omit [Coefficients] [ModularCoefficients] [CoordinateCoefficients] in
ipra_subst modPRightInv [subst_coeffScale, subst_packedEval, subst_inst2, Syn.subst_shift, Syn.shift_subst]

/-- Mod-`p` left inverse property of `Ψ₀` for `packedEval q F r s X F`: for every reduced
vector `V`, `inst2 Ψ₀ (packedEval q F r s X F V) z₀ ≡ V (mod p)`. -/
def modPLeftInv (Ψ₀ : PTm 2) (p q F r s X z₀ : PTm n) : Fm PTm n :=
  Fm.all (coeffScale (Syn.shift q) (Syn.shift F) one (var 0) ≐ var 0 ⟶
    coeffScale (Syn.shift p) (Syn.shift F) one
      (inst2 Ψ₀ (packedEval (Syn.shift q) (Syn.shift F) (Syn.shift r) (Syn.shift s)
        (Syn.shift X) (Syn.shift F) (var 0)) (Syn.shift z₀)) ≐
      coeffScale (Syn.shift p) (Syn.shift F) one (var 0))
omit [Coefficients] [ModularCoefficients] [CoordinateCoefficients] in
ipra_subst modPLeftInv [subst_coeffScale, subst_packedEval, subst_inst2, Syn.subst_shift, Syn.shift_subst]

/-- `Ψ₀` preserves vanishing modulo `p`. -/
def modPKernelPres (Ψ₀ : PTm 2) (p F z₀ : PTm n) : Fm PTm n :=
  Fm.all (coeffScale (Syn.shift p) (Syn.shift F) one (var 0) ≐ coeffZero (Syn.shift p) (Syn.shift F) ⟶
    coeffScale (Syn.shift p) (Syn.shift F) one (inst2 Ψ₀ (var 0) (Syn.shift z₀)) ≐
      coeffZero (Syn.shift p) (Syn.shift F))
omit [Coefficients] [ModularCoefficients] [CoordinateCoefficients] in
ipra_subst modPKernelPres [subst_coeffScale, subst_coeffZero, subst_inst2, Syn.subst_shift, Syn.shift_subst]

/-- Loop invariant for `padicLiftState`. -/
def padicLiftInv (Ψ₀ : PTm 2) (p q F r s X z₀ B j : PTm n) : Fm PTm n :=
  let st := padicLiftState Ψ₀ p q F r s X z₀ j B
  coeffScale q F one (fstT st) ≐ fstT st ⋏
  coeffScale q F one (sndT st) ≐ sndT st ⋏
  coeffAdd q F (packedEval q F r s X F (fstT st)) (coeffScale q F (pw p j) (sndT st)) ≐ coeffScale q F one B
omit [Coefficients] [ModularCoefficients] [CoordinateCoefficients] in
ipra_subst padicLiftInv [subst_coeffScale, subst_fstT, subst_sndT, subst_coeffAdd,
  subst_packedEval, subst_padicLiftState, pw]

private theorem padic_lift_step (Ψ₀ : PTm 2) (p q F r s X z₀ B j : PTm n)
    (hp : Γ ⊢[PRAAx] le one p) (hq : Γ ⊢[PRAAx] le one q) (hd : Γ ⊢[PRAAx] dvd p q)
    (hright : Γ ⊢[PRAAx] modPRightInv Ψ₀ p q F r s X z₀)
    (ih : Γ ⊢[PRAAx] padicLiftInv Ψ₀ p q F r s X z₀ B j) :
    Γ ⊢[PRAAx] padicLiftInv Ψ₀ p q F r s X z₀ B (succ j) := by
  let st := padicLiftState Ψ₀ p q F r s X z₀ j B
  let Aj := fstT st
  let Rj := sndT st
  let u := coeffScale q F one (inst2 Ψ₀ Rj z₀)
  let diff := coeffSub q F Rj (packedEval q F r s X F u)
  let A' := coeffAdd q F Aj (coeffScale q F (pw p j) u)
  let R' := coeffScale q F one (quotientVector p F diff)
  have hst' : Γ ⊢[PRAAx] padicLiftState Ψ₀ p q F r s X z₀ (succ j) B ≐ pairT A' R' :=
    padicLiftState_succ Ψ₀ p q F r s X z₀ j B
  have hAj_red : Γ ⊢[PRAAx] coeffScale q F one Aj ≐ Aj := ih.andE₁
  have hRj_red : Γ ⊢[PRAAx] coeffScale q F one Rj ≐ Rj := ih.andE₂.andE₁
  have hsum_ih : Γ ⊢[PRAAx] coeffAdd q F (packedEval q F r s X F Aj) (coeffScale q F (pw p j) Rj) ≐
      coeffScale q F one B := ih.andE₂.andE₂
  have hA'_red : Γ ⊢[PRAAx] coeffScale q F one A' ≐ A' :=
    coeff_scale_one_add q F Aj (coeffScale q F (pw p j) u) hq hAj_red
      (coeff_scale_one_scale q F (pw p j) u hq)
  have hR'_red : Γ ⊢[PRAAx] coeffScale q F one R' ≐ R' :=
    coeff_scale_one_scale q F one (quotientVector p F diff) hq
  have hr_at := hright.allE Rj
  simp only [Fm.subst_imp, Fm.subst_eq, subst_coeffScale, subst_packedEval, subst_inst2,
    PTm.subst_succ, PTm.subst_zero, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] at hr_at
  have hr_img := hr_at.impE hRj_red
  have hev_u : Γ ⊢[PRAAx] packedEval q F r s X F u ≐ packedEval q F r s X F (inst2 Ψ₀ Rj z₀) :=
    packed_eval_scale_one q F r s X (inst2 Ψ₀ Rj z₀) hq
  have hmod_eq : Γ ⊢[PRAAx] coeffScale p F one Rj ≐ coeffScale p F one (packedEval q F r s X F u) :=
    ((scalar_right_congr p F one hev_u).eqTrans hr_img).eqSymm
  have hdiff_red : Γ ⊢[PRAAx] coeffScale q F one diff ≐ diff := coeff_sub_red q F Rj _ hq hRj_red
  have hdiff_p : Γ ⊢[PRAAx] coeffScale p F one diff ≐ coeffZero p F :=
    scale_p_sub_zero_of_scale_p_eq p q F Rj _ hp hq hd hmod_eq
  have hR'_p : Γ ⊢[PRAAx] coeffScale q F p R' ≐ diff :=
    ((scale_mul q F p one (quotientVector p F diff) hq).eqTrans
      (coeff_scale_congr_scalar q F (quotientVector p F diff) (Common.mul_one_right p))).eqTrans
      (vector_multiple_of_residue_zero p q F diff hp hq hd hdiff_red hdiff_p)
  have hPhiA' : Γ ⊢[PRAAx] packedEval q F r s X F A' ≐
      coeffAdd q F (packedEval q F r s X F Aj) (coeffScale q F (pw p j) (packedEval q F r s X F u)) :=
    (packed_eval_add_vec q F r s X Aj (coeffScale q F (pw p j) u) hq).eqTrans
      (sum_congr q F (.eqRefl _) (packed_eval_scale_vec q F r s X (pw p j) u hq))
  have hR'_step : Γ ⊢[PRAAx] coeffScale q F (pw p (succ j)) R' ≐ coeffScale q F (pw p j) diff :=
    (coeff_scale_congr_scalar q F R' (pw_succ p j)).eqTrans
      ((scale_mul q F (pw p j) p R' hq).eqSymm.eqTrans (scalar_right_congr q F (pw p j) hR'_p))
  have hneg_move : Γ ⊢[PRAAx] coeffScale q F (pw p j) (coeffNeg q F (packedEval q F r s X F u)) ≐
      coeffNeg q F (coeffScale q F (pw p j) (packedEval q F r s X F u)) :=
    (scale_mul q F (pw p j) (pred q) _ hq).eqTrans
      ((coeff_scale_congr_scalar q F _ (mul_comm (pw p j) (pred q))).eqTrans
        (scale_mul q F (pred q) (pw p j) _ hq).eqSymm)
  have hdiff_sc : Γ ⊢[PRAAx] coeffScale q F (pw p j) diff ≐
      coeffSub q F (coeffScale q F (pw p j) Rj) (coeffScale q F (pw p j) (packedEval q F r s X F u)) :=
    (scalar_sum_vec q F (pw p j) Rj _ hq).eqTrans (sum_congr q F (.eqRefl _) hneg_move)
  let X0 := packedEval q F r s X F Aj
  let X1 := coeffScale q F (pw p j) (packedEval q F r s X F u)
  let X2 := coeffScale q F (pw p j) Rj
  have hX1 : Γ ⊢[PRAAx] coeffScale q F one X1 ≐ X1 := coeff_scale_one_scale q F (pw p j) _ hq
  have hX2 : Γ ⊢[PRAAx] coeffScale q F one X2 ≐ X2 := coeff_scale_one_scale q F (pw p j) Rj hq
  have hsum' : Γ ⊢[PRAAx] coeffAdd q F (packedEval q F r s X F A') (coeffScale q F (pw p (succ j)) R') ≐
      coeffScale q F one B := by
    refine (sum_congr q F hPhiA' (hR'_step.eqTrans hdiff_sc)).eqTrans ?_
    refine (add_assoc_vec q F X0 X1 (coeffSub q F X2 X1) hq).eqTrans ?_
    refine (sum_congr q F (.eqRefl X0) (add_comm_vec q F X1 (coeffSub q F X2 X1))).eqTrans ?_
    refine (sum_congr q F (.eqRefl X0) (coeff_sub_add_cancel_of_red q F X2 X1 hq hX2 hX1)).eqTrans ?_
    exact hsum_ih
  let st' := padicLiftState Ψ₀ p q F r s X z₀ (succ j) B
  have hfst' : Γ ⊢[PRAAx] fstT st' ≐ A' := (congrFst hst').eqTrans (fst_pair A' R')
  have hsnd' : Γ ⊢[PRAAx] sndT st' ≐ R' := (congrSnd hst').eqTrans (snd_pair A' R')
  have h1 : Γ ⊢[PRAAx] coeffScale q F one (fstT st') ≐ fstT st' :=
    (scalar_right_congr q F one hfst').eqTrans (hA'_red.eqTrans hfst'.eqSymm)
  have h2 : Γ ⊢[PRAAx] coeffScale q F one (sndT st') ≐ sndT st' :=
    (scalar_right_congr q F one hsnd').eqTrans (hR'_red.eqTrans hsnd'.eqSymm)
  have h3 : Γ ⊢[PRAAx] coeffAdd q F (packedEval q F r s X F (fstT st'))
      (coeffScale q F (pw p (succ j)) (sndT st')) ≐ coeffScale q F one B :=
    (sum_congr q F (monic_eval_congr q F r s X F hfst')
      (scalar_right_congr q F (pw p (succ j)) hsnd')).eqTrans hsum'
  exact .andI h1 (.andI h2 h3)

/-- Correctness of `padicLift`: given `p ∣ q`, `q ∣ p^k`, and a mod-`p` right inverse `Ψ₀`,
`A = padicLift Ψ₀ p q F r s X z₀ k B` is reduced and satisfies `packedEval q F r s X F A = 1 • B`. -/
theorem padic_lift_spec (Ψ₀ : PTm 2) (p q F r s X z₀ k B : PTm n)
    (hp : Γ ⊢[PRAAx] le one p) (hq : Γ ⊢[PRAAx] le one q) (hd : Γ ⊢[PRAAx] dvd p q)
    (hpk : Γ ⊢[PRAAx] dvd q (pw p k))
    (hright : Γ ⊢[PRAAx] modPRightInv Ψ₀ p q F r s X z₀) :
    let A := padicLift Ψ₀ p q F r s X z₀ k B
    Γ ⊢[PRAAx] coeffScale q F one A ≐ A ⋏ packedEval q F r s X F A ≐ coeffScale q F one B := by
  intro A
  have hinv_all : ∀ j : PTm n, Γ ⊢[PRAAx] padicLiftInv Ψ₀ p q F r s X z₀ B j := by
    intro j
    ipra_induct j using [subst_padicLiftInv]
    · let st0 := padicLiftState Ψ₀ p q F r s X z₀ zero B
      have hst0 : Γ ⊢[PRAAx] st0 ≐ pairT (coeffZero q F) (coeffScale q F one B) :=
        padicLiftState_zero Ψ₀ p q F r s X z₀ B
      have hfst0 : Γ ⊢[PRAAx] fstT st0 ≐ coeffZero q F := (congrFst hst0).eqTrans (fst_pair _ _)
      have hsnd0 : Γ ⊢[PRAAx] sndT st0 ≐ coeffScale q F one B := (congrSnd hst0).eqTrans (snd_pair _ _)
      have h0_red : Γ ⊢[PRAAx] coeffScale q F one (fstT st0) ≐ fstT st0 :=
        (scalar_right_congr q F one hfst0).eqTrans ((scalar_zero_vec q F one).eqTrans hfst0.eqSymm)
      have hr0_red : Γ ⊢[PRAAx] coeffScale q F one (sndT st0) ≐ sndT st0 :=
        (scalar_right_congr q F one hsnd0).eqTrans
          ((coeff_scale_one_scale q F one B hq).eqTrans hsnd0.eqSymm)
      have hsum0 : Γ ⊢[PRAAx] coeffAdd q F (packedEval q F r s X F (fstT st0))
          (coeffScale q F (pw p zero) (sndT st0)) ≐ coeffScale q F one B := by
        refine (sum_congr q F ((monic_eval_congr q F r s X F hfst0).eqTrans (packed_eval_zero_vec q F r s X hq))
          ((coeff_scale_congr_scalar q F (sndT st0) (pw_zero p)).eqTrans
            ((scalar_right_congr q F one hsnd0).eqTrans (coeff_scale_one_scale q F one B hq)))).eqTrans ?_
        exact coeff_zero_add_of_red q F (coeffScale q F one B) hq (coeff_scale_one_scale q F one B hq)
      exact .andI h0_red (.andI hr0_red hsum0)
    · ipra_step [ih] with [hp, hq, hd, hright] using [subst_modPRightInv, subst_padicLiftInv]
      exact padic_lift_step Ψ₀ (Syn.shift p) (Syn.shift q) (Syn.shift F) (Syn.shift r)
        (Syn.shift s) (Syn.shift X) (Syn.shift z₀) (Syn.shift B) (var 0) hp hq hd hright ih
  have hinv := hinv_all k
  have hA_red : Γ ⊢[PRAAx] coeffScale q F one A ≐ A := hinv.andE₁
  have hRk_zero : Γ ⊢[PRAAx] coeffScale q F (pw p k) (sndT (padicLiftState Ψ₀ p q F r s X z₀ k B)) ≐
      coeffZero q F :=
    ModularCoefficients.coeff_scale_dvd q F (pw p k) _ hq hpk
  have hev_eq : Γ ⊢[PRAAx] packedEval q F r s X F A ≐ coeffScale q F one B := by
    have hadd_zero := coeff_add_zero_of_red q F (packedEval q F r s X F A) hq
      (monic_eval_reduced q F r s X F A hq)
    exact hadd_zero.eqSymm.eqTrans
      ((sum_congr q F (.eqRefl _) hRk_zero.eqSymm).eqTrans hinv.andE₂.andE₂)
  exact .andI hA_red hev_eq

def padicDivData (p q F V : PTm n) : PTm n := pairT (pairT p (pairT q F)) V
omit [Coefficients] [ModularCoefficients] [CoordinateCoefficients] in
ipra_subst padicDivData

def padicDivStart : PTm 1 :=
  let pqF := fstT (var 0)
  let qF := sndT pqF
  coeffScale (fstT qF) (sndT qF) one (sndT (var 0))

def padicDivStep : PTm 3 :=
  let Vj := var 1
  let pqF := fstT (var 2)
  let p := fstT pqF
  let qF := sndT pqF
  coeffScale (fstT qF) (sndT qF) one (quotientVector p (sndT qF) Vj)

/-- Iterated `p`-adic quotient sequence `V_{j+1} = 1 • (V_j / p)`. -/
def padicDiv (p q F V j : PTm n) : PTm n :=
  ap2 (rec2 padicDivStart padicDivStep) j (padicDivData p q F V)
omit [Coefficients] [ModularCoefficients] [CoordinateCoefficients] in
ipra_subst padicDiv [subst_ap2, subst_padicDivData]

omit [ModularCoefficients] [CoordinateCoefficients] in
theorem padicDiv_zero (p q F V : PTm n) :
    Γ ⊢[PRAAx] padicDiv p q F V zero ≐ coeffScale q F one V := by
  refine (rec2_zero padicDivStart padicDivStep (padicDivData p q F V)).eqTrans ?_
  change Γ ⊢[PRAAx] inst1 padicDivStart (padicDivData p q F V) ≐ _
  ipra_eval [inst1, padicDivStart, padicDivData, subst_coeffScale]

omit [ModularCoefficients] [CoordinateCoefficients] in
theorem padicDiv_succ (p q F V j : PTm n) :
    Γ ⊢[PRAAx] padicDiv p q F V (succ j) ≐
      coeffScale q F one (quotientVector p F (padicDiv p q F V j)) := by
  refine (rec2_succ padicDivStart padicDivStep j (padicDivData p q F V)).eqTrans ?_
  change Γ ⊢[PRAAx] inst3 padicDivStep j (padicDiv p q F V j) (padicDivData p q F V) ≐ _
  unfold padicDivStep
  rw [inst3]
  simp only [subst_coeffScale, subst_quotientVector, subst_fstT, subst_sndT, PTm.subst_succ,
    PTm.subst_zero, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.vecHead, Matrix.vecTail]
  unfold padicDivData
  let dv := pairT (pairT p (pairT q F)) V
  let Vj := padicDiv p q F V j
  have hpqF : Γ ⊢[PRAAx] fstT dv ≐ pairT p (pairT q F) := fst_pair _ _
  have hp : Γ ⊢[PRAAx] fstT (fstT dv) ≐ p :=
    (congrFst hpqF).eqTrans (fst_pair p (pairT q F))
  have hqF : Γ ⊢[PRAAx] sndT (fstT dv) ≐ pairT q F :=
    (congrSnd hpqF).eqTrans (snd_pair p (pairT q F))
  have hq : Γ ⊢[PRAAx] fstT (sndT (fstT dv)) ≐ q :=
    (congrFst hqF).eqTrans (fst_pair q F)
  have hF : Γ ⊢[PRAAx] sndT (sndT (fstT dv)) ≐ F :=
    (congrSnd hqF).eqTrans (snd_pair q F)
  have hqv : Γ ⊢[PRAAx] quotientVector (fstT (fstT dv)) (sndT (sndT (fstT dv))) Vj ≐
      quotientVector p F Vj := by
    ipra_congr (quotientVector (var 0) (var 1) (var 2) : PTm 3) with [hp, hF, .eqRefl Vj]
      using [subst_quotientVector]
  ipra_congr (coeffScale (var 0) (var 1) one (var 2) : PTm 3) with [hq, hF, hqv]
    using [subst_coeffScale]

/-- Mod-`p` injectivity hypothesis for `packedEval q F r s X F`. -/
def evalModPInjective (p q F r s X : PTm n) : Fm PTm n :=
  Fm.all (coeffScale (Syn.shift q) (Syn.shift F) one (var 0) ≐ var 0 ⟶
    coeffScale (Syn.shift p) (Syn.shift F) one
      (packedEval (Syn.shift q) (Syn.shift F) (Syn.shift r) (Syn.shift s)
        (Syn.shift X) (Syn.shift F) (var 0)) ≐ coeffZero (Syn.shift p) (Syn.shift F) ⟶
    coeffScale (Syn.shift p) (Syn.shift F) one (var 0) ≐ coeffZero (Syn.shift p) (Syn.shift F))
omit [Coefficients] [ModularCoefficients] [CoordinateCoefficients] in
ipra_subst evalModPInjective [subst_coeffScale, subst_coeffZero, subst_packedEval,
  Syn.subst_shift, Syn.shift_subst]

def padicInjInv (p q F k V j : PTm n) : Fm PTm n :=
  le j k ⟶
    (coeffScale q F one (padicDiv p q F V j) ≐ padicDiv p q F V j ⋏
     coeffScale q F (pw p j) (padicDiv p q F V j) ≐ coeffScale q F one V)
omit [Coefficients] [ModularCoefficients] [CoordinateCoefficients] in
ipra_subst padicInjInv [subst_coeffScale, subst_padicDiv, pw]

private theorem padic_inj_step (p q F r s X k V j : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (_hk : Γ ⊢[PRAAx] le one k) (hq : Γ ⊢[PRAAx] le one q)
    (hd : Γ ⊢[PRAAx] dvd p q) (hdvd : Γ ⊢[PRAAx] dvd (pw p k) q)
    (hz : Γ ⊢[PRAAx] packedEval q F r s X F V ≐ coeffZero q F)
    (hinj : Γ ⊢[PRAAx] evalModPInjective p q F r s X)
    (ih : Γ ⊢[PRAAx] padicInjInv p q F k V j) :
    Γ ⊢[PRAAx] padicInjInv p q F k V (succ j) := by
  refine .impI ?_
  let Δ := le (succ j) k :: Γ
  have hjk1 : Δ ⊢[PRAAx] le (succ j) k := Prf.hyp0
  have hjk : Δ ⊢[PRAAx] le j k := le_trans (le_succ_self j) hjk1
  have ih' := ih.wk.impE hjk
  let Vj := padicDiv p q F V j
  let V' := padicDiv p q F V (succ j)
  have hVj_red : Δ ⊢[PRAAx] coeffScale q F one Vj ≐ Vj := ih'.andE₁
  have hVj_mul : Δ ⊢[PRAAx] coeffScale q F (pw p j) Vj ≐ coeffScale q F one V := ih'.andE₂
  have hp1 : Δ ⊢[PRAAx] le one p := le_trans Common.one_le_two hp.wk
  have hΦ_pow : Δ ⊢[PRAAx] coeffScale q F (pw p j) (packedEval q F r s X F Vj) ≐ coeffZero q F :=
    (packed_eval_scale_vec q F r s X (pw p j) Vj hq.wk).eqSymm.eqTrans
      ((monic_eval_congr q F r s X F hVj_mul).eqTrans
        ((packed_eval_scale_one q F r s X V hq.wk).eqTrans hz.wk))
  have hΦ_modp : Δ ⊢[PRAAx] coeffScale p F one (packedEval q F r s X F Vj) ≐ coeffZero p F :=
    scale_p_zero_of_scale_pow_zero p q F k j (packedEval q F r s X F Vj)
      hp.wk hjk1 hq.wk hdvd.wk hΦ_pow
  have hinj_w : Δ ⊢[PRAAx] evalModPInjective p q F r s X := hinj.wk
  have hinj_at := hinj_w.allE Vj
  simp only [Fm.subst_imp, Fm.subst_eq, subst_coeffScale, subst_coeffZero, subst_packedEval,
    PTm.subst_succ, PTm.subst_zero, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] at hinj_at
  have hVj_modp : Δ ⊢[PRAAx] coeffScale p F one Vj ≐ coeffZero p F :=
    (hinj_at.impE hVj_red).impE hΦ_modp
  have hmult := vector_multiple_of_residue_zero p q F Vj hp1 hq.wk hd.wk hVj_red hVj_modp
  have hsucc : Δ ⊢[PRAAx] V' ≐ coeffScale q F one (quotientVector p F Vj) := padicDiv_succ p q F V j
  have hV'_red : Δ ⊢[PRAAx] coeffScale q F one V' ≐ V' :=
    (scalar_right_congr q F one hsucc).eqTrans
      ((coeff_scale_one_scale q F one (quotientVector p F Vj) hq.wk).eqTrans hsucc.eqSymm)
  have hV'_p : Δ ⊢[PRAAx] coeffScale q F p V' ≐ Vj :=
    (scalar_right_congr q F p hsucc).eqTrans
      (((scale_mul q F p one (quotientVector p F Vj) hq.wk).eqTrans
        (coeff_scale_congr_scalar q F _ (Common.mul_one_right p))).eqTrans hmult)
  have hV'_pow : Δ ⊢[PRAAx] coeffScale q F (pw p (succ j)) V' ≐ coeffScale q F one V :=
    (coeff_scale_congr_scalar q F V' (pw_succ p j)).eqTrans
      ((scale_mul q F (pw p j) p V' hq.wk).eqSymm.eqTrans
        ((scalar_right_congr q F (pw p j) hV'_p).eqTrans hVj_mul))
  exact .andI hV'_red hV'_pow

/-- Injectivity of `packedEval q F r s X F` modulo `q` (`p^k ∣ q` and `q ∣ p^k`): if
`packedEval q F r s X F V = 0`, then `1 • V = 0`. -/
theorem padic_eval_injective (p q F r s X k V : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hk : Γ ⊢[PRAAx] le one k) (hq : Γ ⊢[PRAAx] le one q)
    (hd : Γ ⊢[PRAAx] dvd p q) (hdvd : Γ ⊢[PRAAx] dvd (pw p k) q) (hpk : Γ ⊢[PRAAx] dvd q (pw p k))
    (hinj : Γ ⊢[PRAAx] evalModPInjective p q F r s X)
    (hz : Γ ⊢[PRAAx] packedEval q F r s X F V ≐ coeffZero q F) :
    Γ ⊢[PRAAx] coeffScale q F one V ≐ coeffZero q F := by
  have hinv_all : ∀ j : PTm n, Γ ⊢[PRAAx] padicInjInv p q F k V j := by
    intro j
    ipra_induct j using [subst_padicInjInv]
    · refine .impI ?_
      have h0 : (le zero k :: Γ) ⊢[PRAAx] padicDiv p q F V zero ≐ coeffScale q F one V :=
        padicDiv_zero p q F V
      have hred : (le zero k :: Γ) ⊢[PRAAx] coeffScale q F one (padicDiv p q F V zero) ≐
          padicDiv p q F V zero :=
        (scalar_right_congr q F one h0).eqTrans ((coeff_scale_one_scale q F one V hq.wk).eqTrans h0.eqSymm)
      have hsc : (le zero k :: Γ) ⊢[PRAAx] coeffScale q F (pw p zero) (padicDiv p q F V zero) ≐
          coeffScale q F one V :=
        (coeff_scale_congr_scalar q F _ (pw_zero p)).eqTrans
          ((scalar_right_congr q F one h0).eqTrans (coeff_scale_one_scale q F one V hq.wk))
      exact .andI hred hsc
    · ipra_step [ih] with [hp, hk, hq, hd, hdvd, hz, hinj] using
        [subst_padicInjInv, subst_packedEval, subst_coeffZero, subst_evalModPInjective, pw]
      exact padic_inj_step (Syn.shift p) (Syn.shift q) (Syn.shift F) (Syn.shift r) (Syn.shift s)
        (Syn.shift X) (Syn.shift k) (Syn.shift V) (var 0) hp hk hq hd hdvd hz hinj ih
  have hk_pair := (hinv_all k).impE (le_refl k)
  exact hk_pair.andE₂.eqSymm.eqTrans (ModularCoefficients.coeff_scale_dvd q F (pw p k) _ hq hpk)

/-- Equality from matching evaluations under `packedEval q F r s X F`. -/
theorem padic_eval_eq_of_eval_eq (p q F r s X k A B : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hk : Γ ⊢[PRAAx] le one k) (hq : Γ ⊢[PRAAx] le one q)
    (hd : Γ ⊢[PRAAx] dvd p q) (hdvd : Γ ⊢[PRAAx] dvd (pw p k) q) (hpk : Γ ⊢[PRAAx] dvd q (pw p k))
    (hinj : Γ ⊢[PRAAx] evalModPInjective p q F r s X)
    (hredA : Γ ⊢[PRAAx] coeffScale q F one A ≐ A)
    (hredB : Γ ⊢[PRAAx] coeffScale q F one B ≐ B)
    (heq : Γ ⊢[PRAAx] packedEval q F r s X F A ≐ packedEval q F r s X F B) :
    Γ ⊢[PRAAx] A ≐ B := by
  have hsub_ev : Γ ⊢[PRAAx] packedEval q F r s X F (coeffSub q F A B) ≐ coeffZero q F :=
    (packed_eval_sub_vec q F r s X A B hq).eqTrans
      ((sum_congr q F heq (.eqRefl _)).eqTrans
        (coeff_sub_self_of_red q F (packedEval q F r s X F B) hq (monic_eval_reduced q F r s X F B hq)))
  have hsub_red := padic_eval_injective p q F r s X k (coeffSub q F A B) hp hk hq hd hdvd hpk hinj hsub_ev
  have hsub_zero := (coeff_sub_red q F A B hq hredA).eqSymm.eqTrans hsub_red
  exact coeff_eq_of_sub_zero_of_red q F A B hq hredA hredB hsub_zero

omit [ModularCoefficients] [CoordinateCoefficients] in
/-- Deriving `evalModPInjective` from a mod-`p` left inverse `(Ψ₀, z₀)` preserving zero modulo `p`. -/
theorem padic_kernel_zero_of_left_inv (Ψ₀ : PTm 2) (p q F r s X z₀ : PTm n)
    (hleft : Γ ⊢[PRAAx] modPLeftInv Ψ₀ p q F r s X z₀)
    (hzero : Γ ⊢[PRAAx] modPKernelPres Ψ₀ p F z₀) :
    Γ ⊢[PRAAx] evalModPInjective p q F r s X := by
  refine .allI (.impI (.impI ?_))
  ipra_scope V sh Δ1 shifting [p, q, F, r, s, X, z₀]
  have hV : Δ1 ⊢[PRAAx] coeffScale q' F' one V ≐ V := Prf.hyp1
  have hΦ : Δ1 ⊢[PRAAx] coeffScale p' F' one (packedEval q' F' r' s' X' F' V) ≐ coeffZero p' F' :=
    Prf.hyp0
  have hleft1 : Δ1 ⊢[PRAAx] modPLeftInv Ψ₀ p' q' F' r' s' X' z₀' := by
    have hs := hleft.shift
    simp only [Fm.shift, subst_modPLeftInv] at hs
    exact hs.wk.wk
  have hzero1 : Δ1 ⊢[PRAAx] modPKernelPres Ψ₀ p' F' z₀' := by
    have hs := hzero.shift
    simp only [Fm.shift, subst_modPKernelPres] at hs
    exact hs.wk.wk
  have hl_at := hleft1.allE V
  simp only [Fm.subst_imp, Fm.subst_eq, subst_coeffScale, subst_packedEval, subst_inst2,
    PTm.subst_succ, PTm.subst_zero, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] at hl_at
  have hz_at := hzero1.allE (packedEval q' F' r' s' X' F' V)
  simp only [Fm.subst_imp, Fm.subst_eq, subst_coeffScale, subst_coeffZero, subst_inst2,
    PTm.subst_succ, PTm.subst_zero, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] at hz_at
  exact (hl_at.impE hV).eqSymm.eqTrans (hz_at.impE hΦ)

end PadicEvalLift

/-! ## Section 3: Monic Presentation Isomorphism and Exponential Transport -/

section MonicPresentationIso

variable [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
  {n : ℕ} {Γ : List (Fm PTm n)}

omit [MonicCoefficients] in
private theorem monic_backward_add (Ψ₀ : PTm 2) (p q F r s X z₀ k B₁ B₂ : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hk : Γ ⊢[PRAAx] le one k) (hq : Γ ⊢[PRAAx] le two q)
    (hd : Γ ⊢[PRAAx] dvd p q) (hdvd : Γ ⊢[PRAAx] dvd (pw p k) q) (hpk : Γ ⊢[PRAAx] dvd q (pw p k))
    (hinj : Γ ⊢[PRAAx] evalModPInjective p q F r s X)
    (hright : Γ ⊢[PRAAx] modPRightInv Ψ₀ p q F r s X z₀) :
    let par := padicLiftParam p q F r s X z₀ k
    Γ ⊢[PRAAx] inst2 (padicLiftBody Ψ₀) (coeffAdd q F B₁ B₂) par ≐
      coeffAdd q F (inst2 (padicLiftBody Ψ₀) B₁ par) (inst2 (padicLiftBody Ψ₀) B₂ par) := by
  intro par
  have posp := le_trans Common.one_le_two hp
  have posq := le_trans Common.one_le_two hq
  have hl12 := padic_lift_spec Ψ₀ p q F r s X z₀ k (coeffAdd q F B₁ B₂) posp posq hd hpk hright
  have hlB1 := padic_lift_spec Ψ₀ p q F r s X z₀ k B₁ posp posq hd hpk hright
  have hlB2 := padic_lift_spec Ψ₀ p q F r s X z₀ k B₂ posp posq hd hpk hright
  have heq12 : Γ ⊢[PRAAx] inst2 (padicLiftBody Ψ₀) (coeffAdd q F B₁ B₂) par ≐
      padicLift Ψ₀ p q F r s X z₀ k (coeffAdd q F B₁ B₂) :=
    inst2_padicLiftBody Ψ₀ p q F r s X z₀ k (coeffAdd q F B₁ B₂)
  have heqB1 : Γ ⊢[PRAAx] inst2 (padicLiftBody Ψ₀) B₁ par ≐ padicLift Ψ₀ p q F r s X z₀ k B₁ :=
    inst2_padicLiftBody Ψ₀ p q F r s X z₀ k B₁
  have heqB2 : Γ ⊢[PRAAx] inst2 (padicLiftBody Ψ₀) B₂ par ≐ padicLift Ψ₀ p q F r s X z₀ k B₂ :=
    inst2_padicLiftBody Ψ₀ p q F r s X z₀ k B₂
  have hL_red : Γ ⊢[PRAAx] coeffScale q F one (inst2 (padicLiftBody Ψ₀) (coeffAdd q F B₁ B₂) par) ≐
      inst2 (padicLiftBody Ψ₀) (coeffAdd q F B₁ B₂) par :=
    (scalar_right_congr q F one heq12).eqTrans (hl12.andE₁.eqTrans heq12.eqSymm)
  have hR1_red : Γ ⊢[PRAAx] coeffScale q F one (inst2 (padicLiftBody Ψ₀) B₁ par) ≐
      inst2 (padicLiftBody Ψ₀) B₁ par :=
    (scalar_right_congr q F one heqB1).eqTrans (hlB1.andE₁.eqTrans heqB1.eqSymm)
  have hR2_red : Γ ⊢[PRAAx] coeffScale q F one (inst2 (padicLiftBody Ψ₀) B₂ par) ≐
      inst2 (padicLiftBody Ψ₀) B₂ par :=
    (scalar_right_congr q F one heqB2).eqTrans (hlB2.andE₁.eqTrans heqB2.eqSymm)
  have hR_red := coeff_scale_one_add q F _ _ posq hR1_red hR2_red
  have hevL : Γ ⊢[PRAAx] packedEval q F r s X F
      (inst2 (padicLiftBody Ψ₀) (coeffAdd q F B₁ B₂) par) ≐ coeffScale q F one (coeffAdd q F B₁ B₂) :=
    (monic_eval_congr q F r s X F heq12).eqTrans hl12.andE₂
  have hevR : Γ ⊢[PRAAx] packedEval q F r s X F
      (coeffAdd q F (inst2 (padicLiftBody Ψ₀) B₁ par) (inst2 (padicLiftBody Ψ₀) B₂ par)) ≐
      coeffScale q F one (coeffAdd q F B₁ B₂) :=
    (packed_eval_add_vec q F r s X _ _ posq).eqTrans
      ((sum_congr q F ((monic_eval_congr q F r s X F heqB1).eqTrans hlB1.andE₂)
        ((monic_eval_congr q F r s X F heqB2).eqTrans hlB2.andE₂)).eqTrans
        (scalar_sum_vec q F one B₁ B₂ posq).eqSymm)
  exact padic_eval_eq_of_eval_eq p q F r s X k _ _ hp hk posq hd hdvd hpk hinj
    hL_red hR_red (hevL.eqTrans hevR.eqSymm)

omit [MonicCoefficients] in
private theorem monic_backward_mul (Ψ₀ : PTm 2) (p q F R S r s X z₀ k B₁ B₂ : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hk : Γ ⊢[PRAAx] le one k) (hq : Γ ⊢[PRAAx] le two q)
    (hd : Γ ⊢[PRAAx] dvd p q) (hdvd : Γ ⊢[PRAAx] dvd (pw p k) q) (hpk : Γ ⊢[PRAAx] dvd q (pw p k))
    (hF : Γ ⊢[PRAAx] le one F)
    (hfwd : Γ ⊢[PRAAx] coeffHom packedEvalBody q F R S q F r s (packedEvalData q F r s X F))
    (hinj : Γ ⊢[PRAAx] evalModPInjective p q F r s X)
    (hright : Γ ⊢[PRAAx] modPRightInv Ψ₀ p q F r s X z₀) :
    let par := padicLiftParam p q F r s X z₀ k
    Γ ⊢[PRAAx] inst2 (padicLiftBody Ψ₀) (coeffMul q F r s B₁ B₂) par ≐
      coeffMul q F R S (inst2 (padicLiftBody Ψ₀) B₁ par) (inst2 (padicLiftBody Ψ₀) B₂ par) := by
  intro par
  have posp := le_trans Common.one_le_two hp
  have posq := le_trans Common.one_le_two hq
  let fdat := packedEvalData q F r s X F
  have hlm := padic_lift_spec Ψ₀ p q F r s X z₀ k (coeffMul q F r s B₁ B₂) posp posq hd hpk hright
  have hlB1 := padic_lift_spec Ψ₀ p q F r s X z₀ k B₁ posp posq hd hpk hright
  have hlB2 := padic_lift_spec Ψ₀ p q F r s X z₀ k B₂ posp posq hd hpk hright
  have heqm : Γ ⊢[PRAAx] inst2 (padicLiftBody Ψ₀) (coeffMul q F r s B₁ B₂) par ≐
      padicLift Ψ₀ p q F r s X z₀ k (coeffMul q F r s B₁ B₂) :=
    inst2_padicLiftBody Ψ₀ p q F r s X z₀ k (coeffMul q F r s B₁ B₂)
  have heqB1 : Γ ⊢[PRAAx] inst2 (padicLiftBody Ψ₀) B₁ par ≐ padicLift Ψ₀ p q F r s X z₀ k B₁ :=
    inst2_padicLiftBody Ψ₀ p q F r s X z₀ k B₁
  have heqB2 : Γ ⊢[PRAAx] inst2 (padicLiftBody Ψ₀) B₂ par ≐ padicLift Ψ₀ p q F r s X z₀ k B₂ :=
    inst2_padicLiftBody Ψ₀ p q F r s X z₀ k B₂
  have hL_red : Γ ⊢[PRAAx] coeffScale q F one (inst2 (padicLiftBody Ψ₀) (coeffMul q F r s B₁ B₂) par) ≐
      inst2 (padicLiftBody Ψ₀) (coeffMul q F r s B₁ B₂) par :=
    (scalar_right_congr q F one heqm).eqTrans (hlm.andE₁.eqTrans heqm.eqSymm)
  have hR_red : Γ ⊢[PRAAx] coeffScale q F one
      (coeffMul q F R S (inst2 (padicLiftBody Ψ₀) B₁ par) (inst2 (padicLiftBody Ψ₀) B₂ par)) ≐
      coeffMul q F R S (inst2 (padicLiftBody Ψ₀) B₁ par) (inst2 (padicLiftBody Ψ₀) B₂ par) :=
    one_product q F R S _ _ posq
  have hevL : Γ ⊢[PRAAx] packedEval q F r s X F
      (inst2 (padicLiftBody Ψ₀) (coeffMul q F r s B₁ B₂) par) ≐ coeffMul q F r s B₁ B₂ :=
    (monic_eval_congr q F r s X F heqm).eqTrans (hlm.andE₂.eqTrans (one_product q F r s B₁ B₂ posq))
  have hevR1 : Γ ⊢[PRAAx] packedEval q F r s X F (inst2 (padicLiftBody Ψ₀) B₁ par) ≐
      coeffScale q F one B₁ :=
    (monic_eval_congr q F r s X F heqB1).eqTrans hlB1.andE₂
  have hevR2 : Γ ⊢[PRAAx] packedEval q F r s X F (inst2 (padicLiftBody Ψ₀) B₂ par) ≐
      coeffScale q F one B₂ :=
    (monic_eval_congr q F r s X F heqB2).eqTrans hlB2.andE₂
  have hmul_sc : Γ ⊢[PRAAx] coeffMul q F r s (coeffScale q F one B₁) (coeffScale q F one B₂) ≐
      coeffMul q F r s B₁ B₂ :=
    (coeff_scalar_left q F r s one B₁ (coeffScale q F one B₂) posq).eqTrans
      ((one_product q F r s B₁ (coeffScale q F one B₂) posq).eqTrans
        ((coeff_scalar_right q F r s one B₁ B₂ posq hF).eqTrans (one_product q F r s B₁ B₂ posq)))
  have hevR : Γ ⊢[PRAAx] packedEval q F r s X F
      (coeffMul q F R S (inst2 (padicLiftBody Ψ₀) B₁ par) (inst2 (padicLiftBody Ψ₀) B₂ par)) ≐
      coeffMul q F r s B₁ B₂ := by
    refine (monic_eval_at q F r s X F _).eqSymm.eqTrans ?_
    refine (coeff_map_mul packedEvalBody q F R S q F r s fdat _ _ hfwd).eqTrans ?_
    exact (mul_pair_congr q F r s ((monic_eval_at q F r s X F _).eqTrans hevR1)
      ((monic_eval_at q F r s X F _).eqTrans hevR2)).eqTrans hmul_sc
  exact padic_eval_eq_of_eval_eq p q F r s X k _ _ hp hk posq hd hdvd hpk hinj
    hL_red hR_red (hevL.eqTrans hevR.eqSymm)

omit [MonicCoefficients] in
private theorem monic_iso_right (Ψ₀ : PTm 2) (p q F r s X z₀ k B : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hq : Γ ⊢[PRAAx] le two q)
    (hd : Γ ⊢[PRAAx] dvd p q) (hpk : Γ ⊢[PRAAx] dvd q (pw p k))
    (hright : Γ ⊢[PRAAx] modPRightInv Ψ₀ p q F r s X z₀) :
    Γ ⊢[PRAAx] inst2 packedEvalBody (inst2 (padicLiftBody Ψ₀) B (padicLiftParam p q F r s X z₀ k))
      (packedEvalData q F r s X F) ≐ coeffScale q F one B := by
  have posp := le_trans Common.one_le_two hp
  have posq := le_trans Common.one_le_two hq
  have hl := padic_lift_spec Ψ₀ p q F r s X z₀ k B posp posq hd hpk hright
  refine (congrInst2 packedEvalBody (inst2_padicLiftBody Ψ₀ p q F r s X z₀ k B) (.eqRefl _)).eqTrans ?_
  exact (monic_eval_at q F r s X F _).eqTrans hl.andE₂

omit [MonicCoefficients] in
private theorem monic_iso_left (Ψ₀ : PTm 2) (p q F r s X z₀ k A : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hk : Γ ⊢[PRAAx] le one k) (hq : Γ ⊢[PRAAx] le two q)
    (hd : Γ ⊢[PRAAx] dvd p q) (hdvd : Γ ⊢[PRAAx] dvd (pw p k) q) (hpk : Γ ⊢[PRAAx] dvd q (pw p k))
    (hinj : Γ ⊢[PRAAx] evalModPInjective p q F r s X)
    (hright : Γ ⊢[PRAAx] modPRightInv Ψ₀ p q F r s X z₀) :
    Γ ⊢[PRAAx] inst2 (padicLiftBody Ψ₀) (inst2 packedEvalBody A (packedEvalData q F r s X F))
      (padicLiftParam p q F r s X z₀ k) ≐ coeffScale q F one A := by
  have posp := le_trans Common.one_le_two hp
  have posq := le_trans Common.one_le_two hq
  have hΦA : Γ ⊢[PRAAx] inst2 packedEvalBody A (packedEvalData q F r s X F) ≐
      packedEval q F r s X F A :=
    monic_eval_at q F r s X F A
  have hl := padic_lift_spec Ψ₀ p q F r s X z₀ k (packedEval q F r s X F A) posp posq hd hpk hright
  have hL_padic : Γ ⊢[PRAAx] inst2 (padicLiftBody Ψ₀) (inst2 packedEvalBody A (packedEvalData q F r s X F))
      (padicLiftParam p q F r s X z₀ k) ≐ padicLift Ψ₀ p q F r s X z₀ k (packedEval q F r s X F A) :=
    (inst2_padicLiftBody Ψ₀ p q F r s X z₀ k _).eqTrans (by ipra_rw [hΦA] using [subst_padicLift])
  have hL_red : Γ ⊢[PRAAx] coeffScale q F one
      (inst2 (padicLiftBody Ψ₀) (inst2 packedEvalBody A (packedEvalData q F r s X F))
        (padicLiftParam p q F r s X z₀ k)) ≐
      inst2 (padicLiftBody Ψ₀) (inst2 packedEvalBody A (packedEvalData q F r s X F))
        (padicLiftParam p q F r s X z₀ k) :=
    (scalar_right_congr q F one hL_padic).eqTrans (hl.andE₁.eqTrans hL_padic.eqSymm)
  have hR_red := coeff_scale_one_scale q F one A posq
  have hevL : Γ ⊢[PRAAx] packedEval q F r s X F
      (inst2 (padicLiftBody Ψ₀) (inst2 packedEvalBody A (packedEvalData q F r s X F))
        (padicLiftParam p q F r s X z₀ k)) ≐ packedEval q F r s X F A :=
    (monic_eval_congr q F r s X F hL_padic).eqTrans (hl.andE₂.eqTrans (monic_eval_reduced q F r s X F A posq))
  have hevR := packed_eval_scale_one q F r s X A posq
  exact padic_eval_eq_of_eval_eq p q F r s X k _ _ hp hk posq hd hdvd hpk hinj
    hL_red hR_red (hevL.eqTrans hevR.eqSymm)

/-- Forward `packedEval` homomorphism between same-modulus, same-width monic packets
`(q, F, R, S) → (q, F, r, s)`. -/
theorem monic_presentation_forward_hom (q F R S r s X : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le two F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hr : Γ ⊢[PRAAx] lt r (pw q F))
    (root : Γ ⊢[PRAAx] packedEval q F r s X F (coeffPower q F R S (basis q F one) F) ≐
      coeffPower q F r s X F) :
    Γ ⊢[PRAAx] coeffHom packedEvalBody q F R S q F r s (packedEvalData q F r s X F) :=
  monic_eval_hom q F R S F r s X hq hF hR (le_trans Common.one_le_two hF) hr root

/-- Backward `p`-adic lift homomorphism `(q, F, r, s) → (q, F, R, S)` given `p^k ∣ q`, `q ∣ p^k`,
and a mod-`p` inverse `(Ψ₀, z₀)`. -/
theorem monic_presentation_backward_hom (Ψ₀ : PTm 2) (p q F R S r s X z₀ k : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hk : Γ ⊢[PRAAx] le one k) (hq : Γ ⊢[PRAAx] le two q)
    (hd : Γ ⊢[PRAAx] dvd p q) (hdvd : Γ ⊢[PRAAx] dvd (pw p k) q) (hpk : Γ ⊢[PRAAx] dvd q (pw p k))
    (hF : Γ ⊢[PRAAx] le two F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) (hr : Γ ⊢[PRAAx] lt r (pw q F))
    (root : Γ ⊢[PRAAx] packedEval q F r s X F (coeffPower q F R S (basis q F one) F) ≐
      coeffPower q F r s X F)
    (hright : Γ ⊢[PRAAx] modPRightInv Ψ₀ p q F r s X z₀)
    (hleft : Γ ⊢[PRAAx] modPLeftInv Ψ₀ p q F r s X z₀)
    (hzero : Γ ⊢[PRAAx] modPKernelPres Ψ₀ p F z₀) :
    Γ ⊢[PRAAx] coeffHom (padicLiftBody Ψ₀) q F r s q F R S (padicLiftParam p q F r s X z₀ k) := by
  have posp := le_trans Common.one_le_two hp
  have posq := le_trans Common.one_le_two hq
  have hF1 := le_trans Common.one_le_two hF
  have hinj := padic_kernel_zero_of_left_inv Ψ₀ p q F r s X z₀ hleft hzero
  have hfwd := monic_presentation_forward_hom q F R S r s X hq hF hR hr root
  let param := padicLiftParam p q F r s X z₀ k
  have hl0 := padic_lift_spec Ψ₀ p q F r s X z₀ k (coeffZero q F) posp posq hd hpk hright
  have h0_eval : Γ ⊢[PRAAx] inst2 (padicLiftBody Ψ₀) (coeffZero q F) param ≐ coeffZero q F := by
    refine padic_eval_eq_of_eval_eq p q F r s X k _ _ hp hk posq hd hdvd hpk hinj ?_
      (scalar_zero_vec q F one) ?_
    · exact (scalar_right_congr q F one (inst2_padicLiftBody Ψ₀ p q F r s X z₀ k _)).eqTrans
        (hl0.andE₁.eqTrans (inst2_padicLiftBody Ψ₀ p q F r s X z₀ k _).eqSymm)
    · exact (monic_eval_congr q F r s X F (inst2_padicLiftBody Ψ₀ p q F r s X z₀ k _)).eqTrans
        (hl0.andE₂.eqTrans ((scalar_zero_vec q F one).eqTrans (packed_eval_zero_vec q F r s X posq).eqSymm))
  have hl1 := padic_lift_spec Ψ₀ p q F r s X z₀ k (coeffUnit q F r s) posp posq hd hpk hright
  have h1_eval : Γ ⊢[PRAAx] inst2 (padicLiftBody Ψ₀) (coeffUnit q F r s) param ≐ coeffUnit q F R S := by
    refine padic_eval_eq_of_eval_eq p q F r s X k _ _ hp hk posq hd hdvd hpk hinj ?_
      (unit_reduced q F R S hq hF1 hR) ?_
    · exact (scalar_right_congr q F one (inst2_padicLiftBody Ψ₀ p q F r s X z₀ k _)).eqTrans
        (hl1.andE₁.eqTrans (inst2_padicLiftBody Ψ₀ p q F r s X z₀ k _).eqSymm)
    · have hfu : Γ ⊢[PRAAx] packedEval q F r s X F (coeffUnit q F R S) ≐ coeffUnit q F r s :=
        (monic_eval_at q F r s X F (coeffUnit q F R S)).eqSymm.eqTrans hfwd.andE₂.andE₁
      exact (monic_eval_congr q F r s X F (inst2_padicLiftBody Ψ₀ p q F r s X z₀ k _)).eqTrans
        (hl1.andE₂.eqTrans ((unit_reduced q F r s hq hF1 hr).eqTrans hfu.eqSymm))
  refine .andI h0_eval (.andI h1_eval (.andI ?_ ?_))
  · ipra_enter with [hp, hk, hq, hd, hdvd, hpk, hinj, hright] using
      [subst_homAdd, subst_padicLiftParam, subst_coeffAdd, subst_coeffScale,
       subst_coeffZero, subst_coeffUnit, subst_packedEval, subst_padicLift,
       subst_evalModPInjective, subst_modPRightInv, pw]
    unfold homAdd
    exact monic_backward_add Ψ₀ _ _ _ _ _ _ _ _ (var 1) (var 0) hp hk hq hd hdvd hpk hinj hright
  · ipra_enter with [hp, hk, hq, hd, hdvd, hpk, hF1, hfwd, hinj, hright] using
      [subst_homMul, subst_padicLiftParam, subst_packedEvalData, subst_coeffMul, subst_coeffScale,
       subst_coeffZero, subst_coeffUnit, subst_packedEval, subst_padicLift,
       subst_evalModPInjective, subst_coeffHom, subst_modPRightInv, pw]
    unfold homMul
    exact monic_backward_mul Ψ₀ _ _ _ _ _ _ _ _ _ _ (var 1) (var 0) hp hk hq hd hdvd hpk hF1 hfwd hinj hright

/-- Full two-sided coefficient-algebra isomorphism between monic presentations
`(q, F, R, S)` and `(q, F, r, s)`. -/
theorem monic_presentation_iso (Ψ₀ : PTm 2) (p q F R S r s X z₀ k : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hk : Γ ⊢[PRAAx] le one k) (hq : Γ ⊢[PRAAx] le two q)
    (hd : Γ ⊢[PRAAx] dvd p q) (hdvd : Γ ⊢[PRAAx] dvd (pw p k) q) (hpk : Γ ⊢[PRAAx] dvd q (pw p k))
    (hF : Γ ⊢[PRAAx] le two F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) (hr : Γ ⊢[PRAAx] lt r (pw q F))
    (root : Γ ⊢[PRAAx] packedEval q F r s X F (coeffPower q F R S (basis q F one) F) ≐
      coeffPower q F r s X F)
    (hright : Γ ⊢[PRAAx] modPRightInv Ψ₀ p q F r s X z₀)
    (hleft : Γ ⊢[PRAAx] modPLeftInv Ψ₀ p q F r s X z₀)
    (hzero : Γ ⊢[PRAAx] modPKernelPres Ψ₀ p F z₀) :
    let fwdData := packedEvalData q F r s X F
    let bwdData := padicLiftParam p q F r s X z₀ k
    Γ ⊢[PRAAx]
      coeffHom packedEvalBody q F R S q F r s fwdData ⋏
      coeffHom (padicLiftBody Ψ₀) q F r s q F R S bwdData ⋏
      Fm.all (inst2 packedEvalBody (inst2 (padicLiftBody Ψ₀) (var 0) (Syn.shift bwdData))
        (Syn.shift fwdData) ≐ coeffScale (Syn.shift q) (Syn.shift F) one (var 0)) ⋏
      Fm.all (inst2 (padicLiftBody Ψ₀) (inst2 packedEvalBody (var 0) (Syn.shift fwdData))
        (Syn.shift bwdData) ≐ coeffScale (Syn.shift q) (Syn.shift F) one (var 0)) := by
  intro fwdData bwdData
  dsimp only [fwdData, bwdData]
  have hfwd := monic_presentation_forward_hom q F R S r s X hq hF hR hr root
  have hbwd := monic_presentation_backward_hom Ψ₀ p q F R S r s X z₀ k hp hk hq hd hdvd hpk
    hF hR hr root hright hleft hzero
  have hinj := padic_kernel_zero_of_left_inv Ψ₀ p q F r s X z₀ hleft hzero
  refine .andI hfwd (.andI hbwd (.andI ?_ ?_))
  · ipra_enter with [hp, hq, hd, hpk, hright] using
      [subst_inst2, subst_packedEvalData, subst_padicLiftParam, subst_packedEval,
       subst_padicLift, subst_coeffScale, subst_modPRightInv, pw]
    exact monic_iso_right Ψ₀ _ _ _ _ _ _ _ _ (var 0) hp hq hd hpk hright
  · ipra_enter with [hp, hk, hq, hd, hdvd, hpk, hinj, hright] using
      [subst_inst2, subst_packedEvalData, subst_padicLiftParam, subst_packedEval,
       subst_padicLift, subst_coeffScale, subst_evalModPInjective, subst_modPRightInv, pw]
    exact monic_iso_left Ψ₀ _ _ _ _ _ _ _ _ (var 0) hp hk hq hd hdvd hpk hinj hright

/-- Specializing `monic_presentation_iso` to modulus `q = p^k` between an alternate monic packet
`(p^k, F, R_alt, S_alt)` and the tower packet `(p^k, F, R_tower, S_tower)` while retaining
explicit alternate vectors `(W_alt, X_alt)` whose images recover `(W_tower, X_tower)`. -/
theorem tower_monic_presentation_iso (Ψ₀ : PTm 2) (p k F R_alt S_alt R_tower S_tower X_to z₀
    W_tower X_tower : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hk : Γ ⊢[PRAAx] le one k)
    (hF : Γ ⊢[PRAAx] le two F) (hR : Γ ⊢[PRAAx] lt R_alt (pw (pw p k) F))
    (hr : Γ ⊢[PRAAx] lt R_tower (pw (pw p k) F))
    (root : Γ ⊢[PRAAx] packedEval (pw p k) F R_tower S_tower X_to F
      (coeffPower (pw p k) F R_alt S_alt (basis (pw p k) F one) F) ≐
      coeffPower (pw p k) F R_tower S_tower X_to F)
    (hright : Γ ⊢[PRAAx] modPRightInv Ψ₀ p (pw p k) F R_tower S_tower X_to z₀)
    (hleft : Γ ⊢[PRAAx] modPLeftInv Ψ₀ p (pw p k) F R_tower S_tower X_to z₀)
    (hzero : Γ ⊢[PRAAx] modPKernelPres Ψ₀ p F z₀)
    (hW_red : Γ ⊢[PRAAx] coeffScale (pw p k) F one W_tower ≐ W_tower)
    (hX_red : Γ ⊢[PRAAx] coeffScale (pw p k) F one X_tower ≐ X_tower) :
    let q := pw p k
    let fwdData := packedEvalData q F R_tower S_tower X_to F
    let bwdData := padicLiftParam p q F R_tower S_tower X_to z₀ k
    let W_alt := inst2 (padicLiftBody Ψ₀) W_tower bwdData
    let X_alt := inst2 (padicLiftBody Ψ₀) X_tower bwdData
    Γ ⊢[PRAAx]
      coeffHom packedEvalBody q F R_alt S_alt q F R_tower S_tower fwdData ⋏
      coeffHom (padicLiftBody Ψ₀) q F R_tower S_tower q F R_alt S_alt bwdData ⋏
      inst2 packedEvalBody W_alt fwdData ≐ W_tower ⋏
      inst2 packedEvalBody X_alt fwdData ≐ X_tower := by
  intro q fwdData bwdData W_alt X_alt
  have posp := le_trans Common.one_le_two hp
  have posq := pw_one_le posp k
  have hq : Γ ⊢[PRAAx] le two q :=
    le_trans (le_congr (.eqRefl two) (pw_one p).eqSymm hp) (pw_le_pw_exp posp hk)
  have hd : Γ ⊢[PRAAx] dvd p q :=
    dvd_congr_left (pw_one p) (pw_dvd_pw (Common.pos_of_one_le posp) hk)
  have hdvd : Γ ⊢[PRAAx] dvd q q := dvd_self' (Common.pos_of_one_le posq)
  have hiso := monic_presentation_iso Ψ₀ p q F R_alt S_alt R_tower S_tower X_to z₀ k
    hp hk hq hd hdvd hdvd hF hR hr root hright hleft hzero
  have hrtW := hiso.andE₂.andE₂.andE₁.allE W_tower
  simp only [Fm.subst_eq, subst_inst2, subst_coeffScale, PTm.subst_succ, PTm.subst_zero,
    Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] at hrtW
  have hrtX := hiso.andE₂.andE₂.andE₁.allE X_tower
  simp only [Fm.subst_eq, subst_inst2, subst_coeffScale, PTm.subst_succ, PTm.subst_zero,
    Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] at hrtX
  exact .andI hiso.andE₁ (.andI hiso.andE₂.andE₁ (.andI (hrtW.eqTrans hW_red) (hrtX.eqTrans hX_red)))

/-- Bidirectional transport of `jetExponential` along the monic presentation isomorphism between
`(p^k, F, R_alt, S_alt)` and `(p^k, F, R_tower, S_tower)`. -/
theorem tower_monic_presentation_exponential_transport (Ψ₀ : PTm 2) (p k F R_alt S_alt R_tower S_tower
    X_to z₀ Z_alt W_tower d N A_alt B_tower m : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hk : Γ ⊢[PRAAx] le one k)
    (hF : Γ ⊢[PRAAx] le two F) (hR : Γ ⊢[PRAAx] lt R_alt (pw (pw p k) F))
    (hr : Γ ⊢[PRAAx] lt R_tower (pw (pw p k) F))
    (root : Γ ⊢[PRAAx] packedEval (pw p k) F R_tower S_tower X_to F
      (coeffPower (pw p k) F R_alt S_alt (basis (pw p k) F one) F) ≐
      coeffPower (pw p k) F R_tower S_tower X_to F)
    (hright : Γ ⊢[PRAAx] modPRightInv Ψ₀ p (pw p k) F R_tower S_tower X_to z₀)
    (hleft : Γ ⊢[PRAAx] modPLeftInv Ψ₀ p (pw p k) F R_tower S_tower X_to z₀)
    (hzero : Γ ⊢[PRAAx] modPKernelPres Ψ₀ p F z₀) :
    let q := pw p k
    let fwdData := packedEvalData q F R_tower S_tower X_to F
    let bwdData := padicLiftParam p q F R_tower S_tower X_to z₀ k
    Γ ⊢[PRAAx]
      jetMap packedEvalBody N fwdData (jetExponential p k F R_alt S_alt Z_alt d N A_alt m) ≐
        jetExponential p k F R_tower S_tower (inst2 packedEvalBody Z_alt fwdData) d N
          (jetMap packedEvalBody N fwdData A_alt) m ⋏
      jetMap (padicLiftBody Ψ₀) N bwdData (jetExponential p k F R_tower S_tower W_tower d N B_tower m) ≐
        jetExponential p k F R_alt S_alt (inst2 (padicLiftBody Ψ₀) W_tower bwdData) d N
          (jetMap (padicLiftBody Ψ₀) N bwdData B_tower) m := by
  intro q fwdData bwdData
  have posp := le_trans Common.one_le_two hp
  have posq := pw_one_le posp k
  have hq : Γ ⊢[PRAAx] le two q :=
    le_trans (le_congr (.eqRefl two) (pw_one p).eqSymm hp) (pw_le_pw_exp posp hk)
  have hd : Γ ⊢[PRAAx] dvd p q :=
    dvd_congr_left (pw_one p) (pw_dvd_pw (Common.pos_of_one_le posp) hk)
  have hdvd : Γ ⊢[PRAAx] dvd q q := dvd_self' (Common.pos_of_one_le posq)
  have hfwd := monic_presentation_forward_hom q F R_alt S_alt R_tower S_tower X_to hq hF hR hr root
  have hbwd := monic_presentation_backward_hom Ψ₀ p q F R_alt S_alt R_tower S_tower X_to z₀ k
    hp hk hq hd hdvd hdvd hF hR hr root hright hleft hzero
  exact .andI
    (jet_map_exponential packedEvalBody p k F R_alt S_alt F R_tower S_tower fwdData Z_alt d N A_alt m
      posq hfwd)
    (jet_map_exponential (padicLiftBody Ψ₀) p k F R_tower S_tower F R_alt S_alt bwdData W_tower
      d N B_tower m posq hbwd)

end MonicPresentationIso

#print axioms coeff_power_iter_fix
#print axioms tower_frob_image_pow_self
#print axioms tower_frob_root_pow_self
#print axioms tower_frobenius_gamma_pow
#print axioms tower_frobenius_recover_X
#print axioms tower_frobenius_gen_from_field
#print axioms coeff_map_sub_of_hom
#print axioms tower_frobenius_lift_mod_p
#print axioms packed_eval_zero_vec
#print axioms packed_eval_add_vec
#print axioms packed_eval_scale_vec
#print axioms packed_eval_scale_one
#print axioms packed_eval_sub_vec
#print axioms scale_p_sub_zero_of_scale_p_eq
#print axioms scale_p_zero_of_scale_pow_zero
#print axioms inst2_padicLiftBody
#print axioms padicLiftState_zero
#print axioms padicLiftState_succ
#print axioms padic_lift_spec
#print axioms padicDiv_zero
#print axioms padicDiv_succ
#print axioms padic_eval_injective
#print axioms padic_eval_eq_of_eval_eq
#print axioms padic_kernel_zero_of_left_inv
#print axioms monic_presentation_forward_hom
#print axioms monic_presentation_backward_hom
#print axioms monic_presentation_iso
#print axioms tower_monic_presentation_iso
#print axioms tower_monic_presentation_exponential_transport

end LeanProofs.IPRA.Algebra.FiniteSeries


