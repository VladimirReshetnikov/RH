import IPRADerivations.Analysis.Trigonometry.Arctangent.Cayley.FiniteTelescopes.GaussianArctangentCayleyStep
import IPRADerivations.Analysis.Integration.Quadrature.BaselQuadrature
import IPRADerivations.Analysis.Exponential.Polynomials.GaussianRationalPolynomialExponential
import IPRADerivations.Analysis.Polynomials.Division.GaussianRationalSyntheticDivision

/-!
# Exact prefixes of the original arctangent quadrature

The prefix is formed from the original factorial-cleared Basel quadrature.
Its increment is the same term used in the conjugate Cayley step. The
cleared prefix estimate holds at every positive mesh size.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianArctangentExponentialPrefix

open_ipra
open BaselQuadrature (Qb uq inst_Qb)
open GaussianRationalPolynomialExponential (factorial_positive)
open Products (fact)
open GaussianArctangentCayleyStep (increment incrementCode)
open GaussianArctangentCayleyValues (denominator denominator_positive imaginaryCode)
open ComplexLogarithmRemainder (scale zeroCode normSq eval_re_code eval_im_code)
open GaussianRationalHorner
  (qzero qadd ofGaussian ofGaussian_canonical ofGaussian_represents canonical_unique qadd_canonical
   qadd_represents represents_congr represents_rescale)
open GaussianRationalMetric (bounded bounded_of_cleared)
open GaussianRootAlgebra (equal_of_values equal_refl re_add im_add re_scale im_scale re_zero im_zero)
open LeanProofs.IPRA.AnalyticNumberTheory.PhiLower (le_mul_mono)
open LeanProofs.IPRA.Foundations.FiniteHausdorff (sum_mono)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def source (M L : PTm n) : Fm PTm n := le one M ⋏ le (two*(M*M)) L

def total (j M L : PTm n) : PTm n := ap2 (sumF Qb) j (pairT M L)

def prefixValue (j M L : PTm n) : PTm n := ofGaussian (scale (two*total j M L) imaginaryCode) (fact L)

def halfI : PTm n := ofGaussian imaginaryCode two

ipra_subst source

ipra_subst total

ipra_subst prefixValue [imaginaryCode, Products.fact]

theorem prefix_ordinate_represents (j M L : PTm n) : Γ ⊢[PRAAx]
    RationalArithmetic.represents (sndT (prefixValue j M L)) (ZT.ofNat (two*total j M L)) (fact L) :=
  GaussianArctangentCayleyValues.imaginary_ordinate
    (ofGaussian_represents (scale (two*total j M L) imaginaryCode) (fact L) (factorial_positive L))

theorem total_succ (j M L : PTm n) : Γ ⊢[PRAAx]
    total (succ j) M L ≐ total j M L+M*uq j M L :=
  (sum_succ Qb j (pairT M L)).eqTrans (congrAdd (.eqRefl _) (inst_Qb j M L))

theorem denominator_upper (j M : PTm n) (hj : Γ ⊢[PRAAx] lt j M) :
    Γ ⊢[PRAAx] le (denominator M j) (two*(M*M)) := by
  unfold denominator; ipra_le sl (le_mul_mono (le_of_lt hj) (le_of_lt hj))

theorem quotient_exact (j M L : PTm n) (hs : Γ ⊢[PRAAx] source M L)
    (hj : Γ ⊢[PRAAx] lt j M) : Γ ⊢[PRAAx] fact L ≐ denominator M j*uq j M L :=
  let hd := RationalIntegerNormalization.positive_form (denominator_positive M j (Prf.andE₁ hs))
  DiophantineNumberTheory.Coprime.eq_of_dvd' hd
    (dvd_congr_left hd.eqSymm (AnalyticNumberTheory.Primes.dvd_fact (le_congr hd (.eqRefl _) (le_trans (denominator_upper j M hj) (Prf.andE₂ hs)))))

theorem prefix_zero (M L : PTm n) : Γ ⊢[PRAAx] prefixValue zero M L ≐ qzero := by
  have hF := factorial_positive (Γ := Γ) L
  exact canonical_unique _ _ _ _ (ofGaussian_canonical _ _ hF) (ofGaussian_canonical _ _ (le_refl one)) hF
    (represents_congr (.eqRefl _)
      (by have e := natEq (sum_zero (Γ := Γ) Qb (pairT M L))
          apply equal_of_values <;>
            simp only [re_scale,im_scale,re_zero,im_zero,imaginaryCode,eval_re_code,eval_im_code,ZT.toZ_ofNat,total] <;>
            ipra_simps
          · ring
          · rw [e]; ring)
      (.eqRefl _) (ofGaussian_represents _ _ hF))
    (represents_congr (.eqRefl _) (equal_refl _) (one_mul _)
      (represents_rescale qzero zeroCode one (fact L) (ofGaussian_represents _ _ (le_refl one))))

theorem prefix_succ (j M L : PTm n) (hs : Γ ⊢[PRAAx] source M L)
    (hj : Γ ⊢[PRAAx] lt j M) :
    Γ ⊢[PRAAx] prefixValue (succ j) M L ≐ qadd (prefixValue j M L) (increment M j) := by
  let a := scale (two*total j M L) imaginaryCode; let b := scale (uq j M L) (incrementCode M)
  have hF := factorial_positive (Γ := Γ) L
  exact canonical_unique _ _ _ _ (ofGaussian_canonical _ _ hF) (qadd_canonical _ _) hF (ofGaussian_represents _ _ hF)
    (represents_congr (.eqRefl _)
      (by have e := natEq (total_succ (Γ := Γ) j M L)
          apply equal_of_values <;>
            simp only [a,b,re_add,im_add,re_scale,im_scale,imaginaryCode,incrementCode,
              eval_re_code,eval_im_code,ZT.toZ_ofNat] <;> ipra_simps
          · ring
          · rw [e]; ring)
      (.eqRefl _)
      (qadd_represents (prefixValue j M L) (increment M j) a b (fact L) hF (ofGaussian_represents _ _ hF)
        (represents_congr (.eqRefl _) (equal_refl _) (quotient_exact j M L hs hj).eqSymm
          (represents_rescale (increment M j) (incrementCode M) (denominator M j) (uq j M L)
            (ofGaussian_represents _ _ (denominator_positive M j (Prf.andE₁ hs)))))))

private theorem estimate_step (j M L : PTm n) (hs : Γ ⊢[PRAAx] source M L)
    (hj : Γ ⊢[PRAAx] lt j M)
    (ih : Γ ⊢[PRAAx] le (M*total j M L) (j*fact L)) :
    Γ ⊢[PRAAx] le (M*total (succ j) M L) (succ j*fact L) :=
  le_congr ((congrMul (.eqRefl _) (total_succ j M L)).eqTrans (by ipra_ring)).eqSymm (by ipra_ring)
    (sum_mono ih (le_congr (.eqRefl _) (quotient_exact j M L hs hj).eqSymm
      (le_mul_mono (le_add_right (M*M) (j*j)) (le_refl (uq j M L)))))

private theorem total_estimate (j M L : PTm n) (hs : Γ ⊢[PRAAx] source M L)
    (hj : Γ ⊢[PRAAx] le j M) : Γ ⊢[PRAAx] le (M*total j M L) (j*fact L) := by
  have all : Γ ⊢[PRAAx] .all (le (var 0) (Syn.shift M) ⟶
      le (Syn.shift M*total (var 0) (Syn.shift M) (Syn.shift L)) (var 0*fact (Syn.shift L))) := by
    refine PRA.qfInd _ ⟨le_QF _ _,le_QF _ _⟩ ?_ ?_
    · simp [Products.fact]
      exact .impI (le_congr ((mul_zero M).eqSymm.eqTrans (congrMul (.eqRefl M) (sum_zero Qb (pairT M L))).eqSymm)
        (zero_mul (fact L)).eqSymm (le_refl zero))
    · simp [Products.fact,subst_repl_shift]
      ipra_enter [guard]
      exact estimate_step _ _ _
        (show Γ.map Fm.shift ⊢[PRAAx] source (Syn.shift M) (Syn.shift L) by simpa only [Fm.shift,subst_source,Syn.shift] using hs.shift).wk.wk
        guard (.impE Prf.hyp1 (le_of_lt guard))
  exact .impE (show Γ ⊢[PRAAx] le j M ⟶ le (M*total j M L) (j*fact L) by simpa [Products.fact] using all.allE j) hj

theorem prefix_bound (j M L : PTm n) (hs : Γ ⊢[PRAAx] source M L)
    (hj : Γ ⊢[PRAAx] le j M) : Γ ⊢[PRAAx] bounded (prefixValue j M L) two one := by
  let a := scale (two*total j M L) imaginaryCode
  have hF := factorial_positive (Γ := Γ) L
  have b := le_mul_mono (le_refl two)
    (RationalValueBounds.positive_cancel (Prf.andE₁ hs) (le_trans (total_estimate j M L hs hj) (le_mul_mono hj (le_refl _))))
  exact bounded_of_cleared _ a (fact L) two one hF (le_refl one) (ofGaussian_represents _ _ hF)
    (le_congr
      ((show Γ ⊢[PRAAx] normSq a ≐ (two*total j M L)*(two*total j M L) by
          ipra_gauss_ring [a, imaginaryCode]).eqSymm.eqTrans (by ipra_ring))
      (by ipra_ring) (le_mul_mono b b))

/-- Upper bound for the cleared actual prefix sum at any live endpoint. -/
theorem total_le (j M L : PTm n) (hs : Γ ⊢[PRAAx] source M L)
    (hj : Γ ⊢[PRAAx] le j M) :
    Γ ⊢[PRAAx] le (M*total j M L) (j*fact L) :=
  total_estimate j M L hs hj

theorem actual_original_arctangent_exponential_prefix_closed :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 3
      (source (var 1) (var 2) ⟶ (lt (var 0) (var 1) ⟶
        prefixValue (succ (var 0)) (var 1) (var 2) ≐
          qadd (prefixValue (var 0) (var 1) (var 2)) (increment (var 1) (var 0)))) :=
  closeUniv 3 (.impI (.impI (prefix_succ _ _ _ Prf.hyp1 Prf.hyp0)))

theorem actual_original_arctangent_exponential_prefix_bound_closed :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 3
      (source (var 1) (var 2) ⟶ (le (var 0) (var 1) ⟶
        bounded (prefixValue (var 0) (var 1) (var 2)) two one)) :=
  closeUniv 3 (.impI (.impI (prefix_bound _ _ _ Prf.hyp1 Prf.hyp0)))


end LeanProofs.IPRA.Analysis.GaussianArctangentExponentialPrefix
