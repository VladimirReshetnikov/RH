import IPRADerivations.AnalyticNumberTheory.Zeta.DirichletWiderBoxBounds
import IPRADerivations.AnalyticNumberTheory.Zeta.EulerFactorBounds
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# Individual margins from a regularized Dirichlet product

Changing the modulus by a multiple adds a finite Euler product. The
identity extends through the removable principal value at one. A lower
bound on the entire product then gives a lower bound for each factor
at the original modulus.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.InflatedReportBoxMargin

open scoped BigOperators
open Complex DirichletCharacter
open WiderBoxMargin (InWiderBox majorant majorant_pos)
open WiderBoxGridPrecision (upper_inputs principal_norm_le nonprincipal_norm_le)

variable {q Q : ℕ} [NeZero q] [NeZero Q]

/-- The Dirichlet function with the principal pole removed. -/
noncomputable def regularizedFactor (χ : DirichletCharacter ℂ q) (z : ℂ) : ℂ := by
  classical
  exact if χ = 1 then LFunctionTrivChar₁ q z else χ.LFunction z

/-- The common product of the regularized factors at a positive modulus. -/
noncomputable def regularizedProduct (Q : ℕ) [NeZero Q] (z : ℂ) : ℂ := by
  classical
  exact ∏ χ : DirichletCharacter ℂ Q, regularizedFactor χ z

/-- The Euler correction over the distinct prime factors of the inflated modulus. -/
noncomputable def levelFactors (Q : ℕ) (χ : DirichletCharacter ℂ q) (z : ℂ) : ℂ :=
  ∏ p ∈ Q.primeFactors, (1 - χ (p : ZMod q) * (p : ℂ)^(-z))

/-- The same change of level applies through the removable principal value. -/
theorem regularizedFactor_changeLevel (hqQ : q ∣ Q) (χ : DirichletCharacter ℂ q)
    (z : ℂ) :
    regularizedFactor (changeLevel hqQ χ) z = regularizedFactor χ z * levelFactors Q χ z := by
  classical
  by_cases hχ : χ = 1
  · subst χ
    rw [changeLevel_one]
    simp only [regularizedFactor]
    have hc : Continuous (fun s : ℂ => LFunctionTrivChar₁ q s *
        levelFactors Q (1 : DirichletCharacter ℂ q) s) := by
      refine (differentiable_LFunctionTrivChar₁ q).continuous.mul ?_
      unfold levelFactors
      refine continuous_finsetProd _ fun p hp => ?_
      have : NeZero p := ⟨(Nat.prime_of_mem_primeFactors hp).ne_zero⟩
      fun_prop
    have he : Set.EqOn (LFunctionTrivChar₁ Q)
        (fun s : ℂ => LFunctionTrivChar₁ q s * levelFactors Q (1 : DirichletCharacter ℂ q) s)
        ({1}ᶜ : Set ℂ) := by
      intro s hs
      have hs' : s ≠ 1 := hs
      simp only [LFunctionTrivChar₁, Function.update_of_ne hs']
      have hQ : LFunctionTrivChar Q s =
          LFunction (changeLevel hqQ (1 : DirichletCharacter ℂ q)) s := by rw [changeLevel_one]
      rw [hQ, LFunction_changeLevel hqQ _ (.inr hs')]
      unfold levelFactors LFunctionTrivChar
      ring
    exact congrFun ((differentiable_LFunctionTrivChar₁ Q).continuous.ext_on
      (dense_compl_singleton 1) hc he) z
  · have hu : changeLevel hqQ χ ≠ 1 := hχ ∘ (changeLevel_eq_one_iff hqQ).mp
    simpa only [regularizedFactor, ite_eq_right hχ, ite_eq_right hu, levelFactors] using
      (LFunction_changeLevel hqQ χ (s := z) (.inl hχ))

private theorem norm_regularizedFactor_le (χ : DirichletCharacter ℂ q) {L H : ℕ} {z : ℂ}
    (hz : InWiderBox L H z) :
    ‖regularizedFactor χ z‖ ≤ (majorant q H : ℝ) := by
  classical
  by_cases h : χ = 1
  · simpa only [regularizedFactor, ite_eq_left h] using principal_norm_le q L H hz
  · simpa only [regularizedFactor, ite_eq_right h] using nonprincipal_norm_le χ h hz

private theorem product_le_factor_mul_majorant (χ : DirichletCharacter ℂ Q) {L H : ℕ} {z : ℂ}
    (hz : InWiderBox L H z) :
    ‖regularizedProduct Q z‖ ≤ ‖regularizedFactor χ z‖*(majorant Q H : ℝ)^(Q.totient-1) := by
  classical
  have hMem : χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ Q)) := Finset.mem_univ χ
  unfold regularizedProduct
  rw [norm_prod, ← Finset.mul_prod_erase _ (fun ψ => ‖regularizedFactor ψ z‖) hMem]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  calc
    _ ≤ ∏ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ Q)).erase χ, (majorant Q H : ℝ) :=
      Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun ψ _ => norm_regularizedFactor_le ψ hz)
    _ = _ := by
      rw [Finset.prod_const, Finset.card_erase_of_mem hMem, Finset.card_univ, ← Nat.card_eq_fintype_card,
        DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ Q]

/-- A lower margin for the inflated product pays for the other factors and
the Euler product of the changed level. This holds at the pole-removed
principal value as well. -/
theorem factor_margin_of_inflated_product (hqQ : q ∣ Q) (χ : DirichletCharacter ℂ q)
    {L H : ℕ} {z : ℂ} {μ : ℝ} (hz : InWiderBox L H z)
    (hμ : μ ≤ ‖regularizedProduct Q z‖) :
    μ/((Q : ℝ)*(majorant Q H : ℝ)^(Q.totient-1)) ≤ ‖regularizedFactor χ z‖ := by
  let B := (majorant Q H : ℝ)^(Q.totient-1)
  have hM : (0 : ℝ) < majorant Q H := by exact_mod_cast majorant_pos Q H
  have hQ : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
  have hB : 0 < B := pow_pos hM _
  have hzRe : 0 ≤ z.re := (by norm_num : (0 : ℝ) ≤ 1/8).trans (upper_inputs L H hz).1
  have hlevel : ‖levelFactors Q χ z‖ ≤ (Q : ℝ) :=
    EulerFactorBounds.norm_euler_product_le Q (fun p => χ (p : ZMod q))
      (fun p => χ.norm_le_one (p : ZMod q)) hzRe
  apply (div_le_iff₀ (mul_pos hQ hB)).2
  calc
    μ ≤ ‖regularizedProduct Q z‖ := hμ
    _ ≤ ‖regularizedFactor (changeLevel hqQ χ) z‖*B :=
      product_le_factor_mul_majorant (changeLevel hqQ χ) hz
    _ = ‖regularizedFactor χ z‖*‖levelFactors Q χ z‖*B := by
      rw [regularizedFactor_changeLevel, norm_mul]
    _ ≤ ‖regularizedFactor χ z‖*(Q : ℝ)*B :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hlevel (norm_nonneg _)) hB.le
    _ = _ := mul_assoc _ _ _

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.InflatedReportBoxMargin
