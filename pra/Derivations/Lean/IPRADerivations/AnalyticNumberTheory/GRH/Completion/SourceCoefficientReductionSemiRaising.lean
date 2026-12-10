import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SourceCoefficientReductionSemiEuler

/-!
# The derivation `x_{l'} ∂/∂x_l` on coefficient buffers and its product rule

At a radix `b`, the variable with the label `l` is the degree `b ^ l`. For two labels `l' < l` put
`δ = b ^ l - b ^ l'`. On a polynomial whose degrees are sums of at most `b - 1` powers of `b`, the
derivation `x_{l'} ∂/∂x_l` sends the monomial of degree `e` to `dg b l e` times the monomial of
degree `e - δ`. So the coefficient of degree `d` of the image of a buffer `C` is
`digitScalar b l (d + δ)` times the coefficient of `C` at `d + δ`.

Definitions, for arbitrary terms:

* `lowerRow A N δ`: the buffer of horizon `N` whose coefficient of degree `e` is the coefficient of
  `A` at `e + δ` (`lower_row_coefficient`);
* `supportAbove C N δ`: every degree with a nonzero coefficient of `C` is at least `δ`;
* `raiseRow C N b l δ = lowerRow (eulerRow C N b l) N δ`, with the coefficient
  `eulerCoefficient C N b l (d + δ)` at `d` (`raise_row_coefficient`).

Proved, for arbitrary terms in an arbitrary context:

* `lower_convolution_left`, `lower_convolution_right`: if the support of `A` is above `δ`, the
  Cauchy sum of `lowerRow A` with a second buffer at `d`, on either side, is the Cauchy sum of `A`
  with that buffer at `d + δ`;
* `euler_support`, `euler_support_above`: at a positive radix a nonzero coefficient of
  `eulerRow C N b l` has degree at least `b ^ l`;
* `raise_convolution`: the product rule. For `δ ≤ b ^ l` and under the digit hypothesis
  `digitSplits P Q N M b l (d + δ)` of `SourceCoefficientReductionSemiEuler`,

      digitScalar b l (d + δ) · (P · Q)[d + δ] = (raiseRow P · Q)[d] + (P · raiseRow Q)[d],

  where `(P · Q)[e]` is the Cauchy sum `degreeConvolution P Q N M e`.

The digit hypothesis is not proved here for any buffers;
`SourceCoefficientReductionSemiEuler.digit_split_of_counts` derives its conclusion at a split whose
two parts are represented by label multiplicities.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceCoefficientReductionSemiRaising

open_ipra
open LeanProofs.ConciseIPRA.PTm (succ)
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.GaussianRationalHorner (qzero qadd qmul)
open LeanProofs.IPRA.Analysis.GaussianRationalSyntheticDivision (qadd_congr qmul_congr qmul_zero_left)
open LeanProofs.IPRA.Analysis.GaussianRationalLowCoefficientConvolution
  (exponentCoefficient exponent_inside exponent_outside)
open LeanProofs.IPRA.Analysis.GaussianRationalDegreeConvolution (degreeConvolution)
open LeanProofs.IPRA.Foundations.BoundedFormulas (subst_up_shift')
open LeanProofs.IPRA.Foundations.MasterCertificate (sequence sequence_decode)
open LeanProofs.IPRA.Probability.ProductPower (dg)
open SourceCoefficientReductionPivotConvolution (parentSplits childSplits convolution_shift)
open SourceCoefficientReductionSemiEuler
  (digitScalar eulerCoefficient eulerRow euler_row_coefficient digitSplits euler_convolution)
open SourceCoefficientReductionSignedScalar (signed_congr_parts signed_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## Congruences -/

private theorem coefficient_congr (C N : PTm n) {e e' : PTm n} (h : Γ ⊢[PRAAx] e ≐ e') :
    Γ ⊢[PRAAx] exponentCoefficient C N e ≐ exponentCoefficient C N e' := by
  ipra_congr (exponentCoefficient (var 0) (var 1) (var 2) : PTm 3) with [.eqRefl C, .eqRefl N, h]

private theorem convolution_congr (P Q N M : PTm n) {e e' : PTm n} (h : Γ ⊢[PRAAx] e ≐ e') :
    Γ ⊢[PRAAx] degreeConvolution P Q N M e ≐ degreeConvolution P Q N M e' := by
  ipra_congr (degreeConvolution (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
    with [.eqRefl P, .eqRefl Q, .eqRefl N, .eqRefl M, h]

/-! ## The buffer shifted down by `δ` -/

/-- The data of `lowerRow`. -/
def lowerData (A N δ : PTm n) : PTm n := pairT A (pairT N δ)

ipra_subst lowerData

/-- The entry program of `lowerRow`: the entry `j` is the coefficient of `A` at `(N - j) + δ`. -/
def lowerBody : PTm 2 :=
  exponentCoefficient (fstT (var 1)) (fstT (sndT (var 1)))
    (monus (fstT (sndT (var 1))) (var 0) + sndT (sndT (var 1)))

/-- The buffer of horizon `N` whose coefficient of degree `e` is the coefficient of `A` at
`e + δ`. -/
def lowerRow (A N δ : PTm n) : PTm n := sequence lowerBody (succ N) (lowerData A N δ)

ipra_subst lowerRow

theorem lower_body_at (A N δ j : PTm n) :
    Γ ⊢[PRAAx] inst2 lowerBody j (lowerData A N δ) ≐ exponentCoefficient A N (monus N j + δ) := by
  simp [lowerBody, lowerData, inst2]
  have t1 := snd_pair (Γ := Γ) A (pairT N δ)
  ipra_congr (exponentCoefficient (var 0) (var 1) (monus (var 1) (var 3) + var 2) : PTm 4)
    with [fst_pair A (pairT N δ), t1.fstE, t1.sndE, .eqRefl j]

/-- The coefficient of degree `e` of `lowerRow A N δ` is the coefficient of `A` at `e + δ`, at
every degree. -/
theorem lower_row_coefficient (A N δ e : PTm n) :
    Γ ⊢[PRAAx] exponentCoefficient (lowerRow A N δ) N e ≐ exponentCoefficient A N (e + δ) :=
  .orE (lt_or_le N e)
    ((exponent_outside _ _ _ Prf.hyp0).eqTrans
      (exponent_outside A N (e + δ) (lt_of_lt_of_le Prf.hyp0 (le_add_right e δ))).eqSymm)
    ((exponent_inside _ _ _ Prf.hyp0).eqTrans
      ((sequence_decode lowerBody (Order.lt_succ_of_le (Common.monus_le_self N e)) (x := lowerData A N δ)).eqTrans
        ((lower_body_at A N δ _).eqTrans
          (coefficient_congr A N (congrAdd (Common.monus_monus_of_le Prf.hyp0) (.eqRefl δ))))))

/-! ## Supports above a degree -/

/-- Every degree with a nonzero coefficient of the buffer `C` of horizon `N` is at least `δ`. -/
def supportAbove (C N δ : PTm n) : Fm PTm n :=
  .all (lt (var 0) (succ (Syn.shift N)) ⟶
    neg (exponentCoefficient (Syn.shift C) (Syn.shift N) (var 0) ≐ qzero) ⟶ le (Syn.shift δ) (var 0))

ipra_subst supportAbove [subst_up_shift']

/-- Read `supportAbove` at a degree with a nonzero coefficient. -/
theorem support_above_at (C N δ i : PTm n) (h : Γ ⊢[PRAAx] supportAbove C N δ)
    (hC : Γ ⊢[PRAAx] neg (exponentCoefficient C N i ≐ qzero)) : Γ ⊢[PRAAx] le δ i := by
  have inside : Γ ⊢[PRAAx] lt i (succ N) :=
    .orE (lt_or_le N i) (.botE _ (.impE hC.wk (exponent_outside C N i Prf.hyp0)))
      (Order.lt_succ_of_le Prf.hyp0)
  ipra_elim h at i with [inside, hC] using [supportAbove]

/-! ## The Cauchy sum with a shifted left factor -/

/-- If the support of `A` is above `δ`, the Cauchy sum of `A` and `Q` at `d + δ` is the Cauchy sum
of `lowerRow A N δ` and `Q` at `d`. -/
theorem lower_convolution_left (A Q N M δ d : PTm n) (support : Γ ⊢[PRAAx] supportAbove A N δ) :
    Γ ⊢[PRAAx] degreeConvolution A Q N M (d + δ) ≐ degreeConvolution (lowerRow A N δ) Q N M d := by
  refine (convolution_congr A Q N M (congrAdd (.eqRefl d) (add_zero δ).eqSymm)).eqTrans
    (convolution_shift A Q N M (lowerRow A N δ) Q N M d δ zero ?_ ?_)
  · unfold parentSplits
    ipra_enter [hi, hP, hQ] with [support]
    have above := support_above_at _ _ _ (var 0) support hP
    exact .andI above (.andI (zero_le _) (.andI
      ((coefficient_congr _ _ ((eq_add_of_le above).eqTrans (add_comm _ _))).eqTrans
        (lower_row_coefficient _ _ _ (monus (var 0) _)).eqSymm)
      (coefficient_congr _ _ (monus_zero _).eqSymm)))
  · unfold childSplits
    ipra_enter [hi, hP, hQ]
    exact .andI (lower_row_coefficient _ _ _ (var 0)).eqSymm (coefficient_congr _ _ (add_zero _))

/-! ## The Cauchy sum with a shifted right factor -/

/-- If the support of `B` is above `δ`, the Cauchy sum of `P` and `B` at `d + δ` is the Cauchy sum
of `P` and `lowerRow B M δ` at `d`. -/
theorem lower_convolution_right (P B N M δ d : PTm n) (support : Γ ⊢[PRAAx] supportAbove B M δ) :
    Γ ⊢[PRAAx] degreeConvolution P B N M (d + δ) ≐ degreeConvolution P (lowerRow B M δ) N M d := by
  refine (convolution_congr P B N M (congrAdd (.eqRefl d) (zero_add δ).eqSymm)).eqTrans
    (convolution_shift P B N M P (lowerRow B M δ) N M d zero δ ?_ ?_)
  · unfold parentSplits
    ipra_enter [hi, hP, hQ] with [support]
    have above := support_above_at _ _ _ _ support hQ
    exact .andI (zero_le _) (.andI above (.andI
      (coefficient_congr _ _ (monus_zero _).eqSymm)
      ((coefficient_congr _ _ ((eq_add_of_le above).eqTrans (add_comm _ _))).eqTrans
        (lower_row_coefficient _ _ _ _).eqSymm)))
  · unfold childSplits
    ipra_enter [hi, hP, hQ]
    exact .andI (coefficient_congr _ _ (add_zero _)) (lower_row_coefficient _ _ _ (monus _ (var 0))).eqSymm

/-! ## The support of the Euler buffer -/

/-- At a positive radix, a degree with a nonzero coefficient of `x_l ∂/∂x_l C` is at least
`b ^ l`. -/
theorem euler_support (C N b l i : PTm n) (hb : Γ ⊢[PRAAx] b ≐ succ (pred b))
    (h : Γ ⊢[PRAAx] neg (eulerCoefficient C N b l i ≐ qzero)) : Γ ⊢[PRAAx] le (pw b l) i :=
  .orE (lt_or_le i (pw b l))
    (.botE _ (.impE h.wk ((qmul_congr ((signed_congr_parts
      ((congrAp2 remF (Division.div_mod_of_lt (Common.pos_pw hb.wk l) Prf.hyp0).andE₁ (.eqRefl b)).eqTrans
        (rem_zero b)) (.eqRefl zero)).eqTrans signed_zero) (.eqRefl _)).eqTrans (qmul_zero_left _))))
    Prf.hyp0

/-- At a positive radix the support of `eulerRow C N b l` is above every `δ ≤ b ^ l`. -/
theorem euler_support_above (C N b l δ : PTm n) (hb : Γ ⊢[PRAAx] b ≐ succ (pred b))
    (hδ : Γ ⊢[PRAAx] le δ (pw b l)) : Γ ⊢[PRAAx] supportAbove (eulerRow C N b l) N δ := by
  unfold supportAbove
  ipra_enter [hi, hC] with [hb, hδ]
  exact le_trans hδ (euler_support _ _ _ _ (var 0) hb
    (.impI (.impE hC.wk ((euler_row_coefficient _ _ _ _ (var 0)).eqTrans Prf.hyp0))))

/-! ## The derivation `x_{l'} ∂/∂x_l` -/

/-- The buffer of horizon `N` whose coefficient of degree `d` is the digit scalar of `d + δ` at the
label `l` times the coefficient of `C` at `d + δ`. For `δ = b ^ l - b ^ l'` these are the
coefficients of `x_{l'} ∂/∂x_l` applied to `C`. -/
def raiseRow (C N b l δ : PTm n) : PTm n := lowerRow (eulerRow C N b l) N δ

ipra_subst raiseRow

theorem raise_row_coefficient (C N b l δ d : PTm n) :
    Γ ⊢[PRAAx] exponentCoefficient (raiseRow C N b l δ) N d ≐ eulerCoefficient C N b l (d + δ) :=
  (lower_row_coefficient (eulerRow C N b l) N δ d).eqTrans (euler_row_coefficient C N b l (d + δ))

/-- The product rule for `x_{l'} ∂/∂x_l`, with `δ ≤ b ^ l` the difference of the two degrees: under
the digit hypothesis at the degree `d + δ`, the digit scalar of `d + δ` times the Cauchy sum of `P`
and `Q` at `d + δ` is the Cauchy sum of `raiseRow P` and `Q` plus the Cauchy sum of `P` and
`raiseRow Q`, at `d`. -/
theorem raise_convolution (P Q N M b l δ d : PTm n) (hb : Γ ⊢[PRAAx] b ≐ succ (pred b))
    (hδ : Γ ⊢[PRAAx] le δ (pw b l)) (splits : Γ ⊢[PRAAx] digitSplits P Q N M b l (d + δ)) :
    Γ ⊢[PRAAx] qmul (digitScalar b l (d + δ)) (degreeConvolution P Q N M (d + δ)) ≐
      qadd (degreeConvolution (raiseRow P N b l δ) Q N M d) (degreeConvolution P (raiseRow Q M b l δ) N M d) :=
  (euler_convolution P Q N M b l (d + δ) splits).eqTrans
    (qadd_congr (lower_convolution_left (eulerRow P N b l) Q N M δ d (euler_support_above P N b l δ hb hδ))
      (lower_convolution_right P (eulerRow Q M b l) N M δ d (euler_support_above Q M b l δ hb hδ)))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceCoefficientReductionSemiRaising
