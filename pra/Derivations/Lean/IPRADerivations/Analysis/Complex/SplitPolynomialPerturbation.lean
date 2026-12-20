import IPRADerivations.Analysis.Inequalities.NormedProducts
import IPRADerivations.Analysis.Complex.OneSidedSplitPolynomial
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Polynomial.CauchyBound

/-!
# Perturbation of a finite indexed split polynomial

An indexed factorization retains multiplicity. Uniform bounds on the affine
factors convert a per-root perturbation into an evaluation error, with an
explicit charge in the number of indexed roots.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SplitPolynomialPerturbation

open Polynomial OneSidedSplitPolynomial
open scoped BigOperators NNReal

open LeanProofs.IPRA.Analysis.NormedRingEstimates (norm_product_le)

/-- Changing each factor by at most `ε` changes the finite product by
at most `s.card * ε * U^s.card` when all factors have norm at most `U`. -/
theorem norm_prod_sub_prod_le {ι : Type*} (s : Finset ι) (f g : ι → ℂ) {U ε : ℝ}
    (hU : 1 ≤ U) (hε : 0 ≤ ε)
    (hf : ∀ i ∈ s, ‖f i‖ ≤ U) (hg : ∀ i ∈ s, ‖g i‖ ≤ U)
    (hdiff : ∀ i ∈ s, ‖f i - g i‖ ≤ ε) :
    ‖(∏ i ∈ s, f i) - (∏ i ∈ s, g i)‖ ≤ s.card * ε * U ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hhf i hi := hf i (Finset.mem_insert_of_mem hi)
    have hhg i hi := hg i (Finset.mem_insert_of_mem hi)
    let F := ∏ i ∈ s, f i; let G := ∏ i ∈ s, g i
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.card_insert_of_notMem ha,
      show f a*F - g a*G = f a*(F-G) + (f a-g a)*G by ring]
    calc
      _ ≤ U*(s.card*ε*U^s.card) + ε*U^s.card := norm_add_le_of_le
        (norm_mul_le_of_le (hf a (Finset.mem_insert_self a s))
          (ih hhf hhg fun i hi => hdiff i (Finset.mem_insert_of_mem hi)))
        (norm_mul_le_of_le (hdiff a (Finset.mem_insert_self a s)) (norm_product_le s g hhg))
      _ ≤ U*(s.card*ε*U^s.card) + ε*U^(s.card+1) := add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hU (Nat.le_succ _)) hε)
      _ = _ := by push_cast; rw [pow_succ]; ring

/-- With a fixed leading coefficient, only the affine factors contribute
to the error. Repeated roots are charged once per index. -/
theorem eval_sub_le_of_root_distances {ι : Type*} (s : Finset ι) (α β : ι → ℂ)
    (leading z : ℂ) {U ε : ℝ} (hU : 1 ≤ U) (hε : 0 ≤ ε)
    (hα : ∀ i ∈ s, ‖z - α i‖ ≤ U) (hβ : ∀ i ∈ s, ‖z - β i‖ ≤ U)
    (hclose : ∀ i ∈ s, ‖α i - β i‖ ≤ ε) :
    ‖(splitPolynomial s α leading).eval z - (splitPolynomial s β leading).eval z‖ ≤
      ‖leading‖ * (s.card * ε * U ^ s.card) := by
  simp only [eval_splitPolynomial, ← mul_sub, norm_mul]
  refine mul_le_mul_of_nonneg_left (norm_prod_sub_prod_le s _ _ hU hε hα hβ fun i hi => ?_)
    (norm_nonneg _)
  rw [show z - α i - (z - β i) = β i - α i by ring, norm_sub_rev]
  exact hclose i hi

/-- Factor the original polynomial as the same split representation used
by the left-contour bound, preserving its degree and root multiplicities. -/
theorem exists_indexed_split (P : Polynomial ℂ) :
    ∃ n : ℕ, ∃ roots : Fin n → ℂ, n = P.natDegree ∧
      splitPolynomial Finset.univ roots P.leadingCoeff = P ∧
      ∀ i, roots i ∈ P.roots := by
  refine ⟨P.roots.toList.length, fun i => P.roots.toList[i.val],
    (Multiset.length_toList _).trans IsAlgClosed.card_roots_eq_natDegree, ?_,
    fun i => Multiset.mem_toList.1 (List.getElem_mem i.isLt)⟩
  rw [splitPolynomial, Fin.prod_univ_fun_getElem _ (fun a : ℂ => X - C a),
    Multiset.prod_map_toList]
  exact (IsAlgClosed.splits P).eq_prod_roots.symm

/-- The factorization also gives a uniform root magnitude bound expressed
in the coefficients of the input polynomial. -/
theorem exists_indexed_split_with_root_bound (P : Polynomial ℂ) (hP : P ≠ 0) :
    ∃ n : ℕ, ∃ roots : Fin n → ℂ, n = P.natDegree ∧
      splitPolynomial Finset.univ roots P.leadingCoeff = P ∧
      ∀ i, ‖roots i‖ < P.cauchyBound := by
  obtain ⟨n, roots, hn, hsplit, hroots⟩ := exists_indexed_split P
  exact ⟨n, roots, hn, hsplit, fun i => ((mem_roots hP).1 (hroots i)).norm_lt_cauchyBound hP⟩

/-- A numerator grid of mesh `1/D` gives a root bound of `D*M+1`
once the leading coefficient pays at least one mesh unit. -/
theorem cauchyBound_le_of_coefficient_bounds (P : Polynomial ℂ) {D M : ℝ}
    (hD : 0 < D) (hM : 0 ≤ M) (hlead : 1/D ≤ ‖P.leadingCoeff‖)
    (hcoef : ∀ j < P.natDegree, ‖P.coeff j‖ ≤ M) :
    (P.cauchyBound : ℝ) ≤ D*M+1 := by
  have hsup : (Finset.range P.natDegree).sup (fun j => ‖P.coeff j‖₊) ≤ (⟨M, hM⟩ : ℝ≥0) :=
    Finset.sup_le_iff.2 fun j hj => hcoef j (Finset.mem_range.1 hj)
  have hlead' : 0 < ‖P.leadingCoeff‖ := (one_div_pos.2 hD).trans_le hlead
  simp only [Polynomial.cauchyBound, NNReal.coe_add, NNReal.coe_div, coe_nnNorm, NNReal.coe_one]
  refine _root_.add_le_add ((div_le_iff₀ hlead').2 ?_) le_rfl
  calc
    _ ≤ M := NNReal.coe_le_coe.2 hsup
    _ ≤ M * (‖P.leadingCoeff‖ * D) := le_mul_of_one_le_right hM ((div_le_iff₀ hD).1 hlead)
    _ = D * M * ‖P.leadingCoeff‖ := by ring

/-- A single perturbed split polynomial approximates a centered polynomial
on the whole small disk. The radius `R` pays for exact roots of the polynomial
in its centered variable. `approx` can be any certified coefficient grid. -/
theorem exists_shifted_indexed_split_of_root_approximation (P : Polynomial ℂ)
    (hP : P ≠ 0) (c : ℂ) (approx : ℂ → ℂ) {S R ε : ℝ}
    (hS : 0 ≤ S) (hR : (P.cauchyBound : ℝ) ≤ R) (hε : 0 ≤ ε) (hε₁ : ε ≤ 1)
    (hclose : ∀ x, ‖x‖ ≤ R → ‖approx x - x‖ ≤ ε) :
    ∃ n : ℕ, ∃ roots : Fin n → ℂ, n = P.natDegree ∧
      (∀ i, ‖roots i‖ ≤ R) ∧
      ∀ z, ‖z-c‖ ≤ S →
        ‖(splitPolynomial Finset.univ (fun i => c+approx (roots i)) P.leadingCoeff).eval z -
          P.eval (z-c)‖ ≤ ‖P.leadingCoeff‖ * (n * ε * (1+S+R)^n) := by
  obtain ⟨n, roots, hn, hsplit, hb⟩ := exists_indexed_split_with_root_bound P hP
  have hroot i := (hb i).le.trans hR
  have hR₀ : 0 ≤ R := (NNReal.coe_nonneg P.cauchyBound).trans hR
  refine ⟨n, roots, hn, hroot, fun z hz => ?_⟩
  have heval := eval_sub_le_of_root_distances Finset.univ (approx ∘ roots) roots
    P.leadingCoeff (z - c) (U := 1 + S + R) (by linarith) hε
    (fun i _ => ?_) (fun i _ => (norm_sub_le _ _).trans (by linarith [hroot i]))
    (fun i _ => hclose _ (hroot i))
  · rw [show (splitPolynomial Finset.univ (fun i => c + approx (roots i)) P.leadingCoeff).eval z =
      (splitPolynomial Finset.univ (approx ∘ roots) P.leadingCoeff).eval (z - c) by
        simp only [eval_splitPolynomial, Function.comp_apply, sub_sub]]
    simpa only [hsplit, Finset.card_univ, Fintype.card_fin] using heval
  · dsimp only [Function.comp_apply]
    have hsum := norm_add_le (roots i) (approx (roots i) - roots i)
    rw [add_sub_cancel] at hsum
    linarith [norm_sub_le (z - c) (approx (roots i)), hroot i, hclose _ (hroot i)]

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SplitPolynomialPerturbation

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedRightContourContinuousMargin

open LeanProofs.IPRA.Analysis.NormedRingEstimates (norm_factor_ge_of_product_margin)
open scoped BigOperators

/-- Uniform allowance for one individual factor obtained by dividing the
full product margin by caps on the lead and on every other factor. -/
theorem individual_of_product_margin {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (b z : ℂ) (α : ι → ℂ) (M : ℝ) (hM : 1 ≤ M)
    (hb : ‖b‖ ≤ M) (hcap : ∀ i ∈ s, ‖z-α i‖ ≤ M)
    (hm : (1/8 : ℝ) ≤ ‖b*(∏ i ∈ s, (z-α i))‖) (i : ι) (hi : i ∈ s) :
    1/(8*M^(s.card+1)) ≤ ‖z-α i‖ := by
  have hM₀ := zero_lt_one.trans_le hM
  rw [← div_div]
  exact (div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1/8)
    (pow_pos hM₀ _) (pow_le_pow_right₀ hM (Nat.le_succ s.card))).trans
    (norm_factor_ge_of_product_margin s (fun j => z-α j) hM₀ hb hcap hm hi)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedRightContourContinuousMargin
