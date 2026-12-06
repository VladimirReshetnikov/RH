import IPRADerivations.Analysis.Logarithm.FiniteSeries.Composition.GaussianFiniteLogarithmCoefficientRecursion
import IPRADerivations.Analysis.Exponential.FiniteSeries.Products.GaussianScalarExponentialProductTail
import IPRADerivations.Analysis.Names.Scaling.GaussianNamedNaturalScale
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.GaussianRationalLowerBounds

/-! Arbitrary-order finite derivative bounds for the normalized rational
quotient chart used by the centered prime-remainder transform. -/

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderQuotientJetBound

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm formula)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (qsub bounded boundedSyntax bounded_formula subst_bounded)
open GaussianRationalReciprocal (reciprocal qone bound_congr bounded_difference_one bounded_product_one)
open GaussianRationalLowerBounds (lower inverse_bound reciprocal_identity_of_lower)
open GaussianRationalLowCoefficientConvolution (exponentCoefficient subst_exponentCoefficient data subst_data product_exponent)
open GaussianRationalCoefficientRecursion (priorSum priorBody prior_at subst_priorSum)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr qsub_congr qadd_sub_cancel canonicalCoefficients)
open GaussianRationalPolynomialProduct (product)
open GaussianRationalNaturalScale (natScale natScale_as_product)
open GaussianNamedNaturalScale (natural_point_bound)
open GaussianFiniteLogarithmCoefficientRecursion (cauchy_to_prior)
open GaussianScalarExponentialProductTail (sum_bound)
open GaussianCoefficientNameBounds (bounded_radius_mono_same)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def coefficientBounds (C d M K : PTm n) : Fm PTm n :=
  .all (lt (var 0) (succ (Syn.shift K)) ⟶ bounded (exponentCoefficient (Syn.shift C) (Syn.shift d) (var 0))
    (Syn.shift M) one)

ipra_subst coefficientBounds [Syn.subst_shift,Syn.shift_subst]

private theorem at_coefficient (C d M K e : PTm n) (h : Γ ⊢[PRAAx] coefficientBounds C d M K)
    (he : Γ ⊢[PRAAx] le e K) : Γ ⊢[PRAAx] bounded (exponentCoefficient C d e) M one := by
  ipra_elim h at e with [Common.lt_succ_of_le he] using [coefficientBounds]

def quotientRecursion (P Q H dP dQ dH V K : PTm n) : Fm PTm n :=
  .all (lt (var 0) (succ (Syn.shift K)) ⟶
    exponentCoefficient (Syn.shift H) (Syn.shift dH) (var 0) ≐
      qmul (Syn.shift V) (qsub (exponentCoefficient (Syn.shift P) (Syn.shift dP) (var 0))
        (priorSum (Syn.shift Q) (Syn.shift dQ) (Syn.shift H) (Syn.shift dH) (var 0))))

ipra_subst quotientRecursion [Syn.subst_shift,Syn.shift_subst]

private theorem quotient_row_bound (P Q H dP dQ dH V M D K A e : PTm n)
    (hP : Γ ⊢[PRAAx] coefficientBounds P dP M K) (hQ : Γ ⊢[PRAAx] coefficientBounds Q dQ M K)
    (hV : Γ ⊢[PRAAx] bounded V D one) (he : Γ ⊢[PRAAx] le e K)
    (hH : Γ ⊢[PRAAx] quotientRecursion P Q H dP dQ dH V K)
    (hold : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift e) ⟶
      bounded (exponentCoefficient (Syn.shift H) (Syn.shift dH) (var 0)) (Syn.shift A) one)) :
    Γ ⊢[PRAAx] bounded (exponentCoefficient H dH e) (D*(M+e*(A*M))) one := by
  have eq : Γ ⊢[PRAAx] exponentCoefficient H dH e ≐
      qmul V (qsub (exponentCoefficient P dP e) (priorSum Q dQ H dH e)) := by
    ipra_elim hH at e with [Common.lt_succ_of_le he] using [quotientRecursion]
  have pr : Γ ⊢[PRAAx] bounded (priorSum Q dQ H dH e) (e*(A*M)) one := by
    refine sum_bound priorBody e (data Q H dQ dH e) (A*M) one (le_refl _) ?_
    ipra_enter [hi] with [hQ, he] using [subst_coefficientBounds, subst_data, one]
    exact bound_congr (prior_at _ _ _ _ _ _).eqSymm (.eqRefl _) (.eqRefl _)
      (bounded_product_one (hold.allOpen.wk.impE hi)
        (at_coefficient _ _ _ _ _ hQ (le_trans (Common.monus_le_self _ _) he)))
  exact bound_congr eq.eqSymm (.eqRefl _) (.eqRefl _)
    (bounded_product_one hV (bounded_difference_one (at_coefficient _ _ _ _ _ hP he) pr))

private def profile (H d A B r : PTm n) : Fm PTm n :=
  .all (lt (var 0) (succ (Syn.shift r)) ⟶ bounded (exponentCoefficient (Syn.shift H) (Syn.shift d) (var 0))
    (Syn.shift A*pw (Syn.shift B) (var 0)) one)

private def profileSyntax (H d A B r : PTm n) : BFm n :=
  .all (succ r) (boundedSyntax (exponentCoefficient (Syn.shift H) (Syn.shift d) (var 0))
    (Syn.shift A*pw (Syn.shift B) (var 0)) one)

private theorem profile_formula (H d A B r : PTm n) : formula (profileSyntax H d A B r) = profile H d A B r := by
  simp only [profileSyntax,formula,bounded_formula,profile,Syn.shift,PTm.subst_succ]

ipra_subst profile [Syn.subst_shift,Syn.shift_subst]

private theorem profile_at (H d A B r i : PTm n) (h : Γ ⊢[PRAAx] profile H d A B r)
    (hi : Γ ⊢[PRAAx] le i r) : Γ ⊢[PRAAx] bounded (exponentCoefficient H d i) (A*pw B i) one := by
  ipra_elim h at i with [Common.lt_succ_of_le hi] using [profile]

private theorem profile_zero (H d A B : PTm n)
    (h : Γ ⊢[PRAAx] bounded (exponentCoefficient H d zero) (A*pw B zero) one) :
    Γ ⊢[PRAAx] profile H d A B zero := by
  unfold profile
  ipra_enter [hi] with [h] using [one]
  have h0 := le_antisymm ((succ_monus_succ _ _).eqSymm.eqTrans hi) (zero_le _)
  exact bound_congr (GaussianRationalPolynomialExponentialStability.exponent_congr (.eqRefl _) (.eqRefl _) h0.eqSymm)
    (congrMul (.eqRefl _) (congrAp2 powF h0.eqSymm (.eqRefl _))) (.eqRefl _) h

private theorem profile_extend (H d A B r : PTm n) (old : Γ ⊢[PRAAx] profile H d A B r)
    (next : Γ ⊢[PRAAx] bounded (exponentCoefficient H d (succ r)) (A*pw B (succ r)) one) :
    Γ ⊢[PRAAx] profile H d A B (succ r) := by
  unfold profile
  ipra_enter [hi] with [old, next] using [subst_profile, one]
  refine .orE (lt_or_eq_of_le ((succ_monus_succ _ _).eqSymm.eqTrans hi)) ?_ ?_
  · ipra_branch hlt with [old]
    exact profile_at _ _ _ _ _ _ old ((succ_monus_succ _ _).eqSymm.eqTrans hlt)
  · ipra_branch heq with [next]
    exact bound_congr (GaussianRationalPolynomialExponentialStability.exponent_congr (.eqRefl _) (.eqRefl _) heq.eqSymm)
      (congrMul (.eqRefl _) (congrAp2 powF heq.eqSymm (.eqRefl _))) (.eqRefl _) next

private def law (H d A B K r : PTm n) : Fm PTm n := le r K ⟶ profile H d A B r

ipra_subst law [subst_profile]

private theorem law_step (P Q H dP dQ dH V M D K r : PTm n)
    (hP : Γ ⊢[PRAAx] coefficientBounds P dP M K) (hQ : Γ ⊢[PRAAx] coefficientBounds Q dQ M K)
    (hV : Γ ⊢[PRAAx] bounded V D one) (hRec : Γ ⊢[PRAAx] quotientRecursion P Q H dP dQ dH V K)
    (ih : Γ ⊢[PRAAx] law H dH (D*M) (succ (K*(D*M))) K r) :
    Γ ⊢[PRAAx] law H dH (D*M) (succ (K*(D*M))) K (succ r) := by
  let A := D*M
  let B := succ (K*A)
  let e := succ r
  let E := A*pw B r
  unfold law
  ipra_enter [he] with [hP, hQ, hV, hRec, ih]
  have old := ih.impE (le_trans (le_succ_self r) he)
  refine profile_extend H dH A B r old ?_
  have previous : (le e K :: Γ) ⊢[PRAAx] .all (lt (var 0) (Syn.shift e) ⟶
      bounded (exponentCoefficient (Syn.shift H) (Syn.shift dH) (var 0)) (Syn.shift E) one) := by
    ipra_enter [hi] with [old] using [e, E, A, B, subst_profile, one]
    have hi' := (succ_monus_succ _ _).eqSymm.eqTrans hi
    exact bounded_radius_mono_same (le_refl one)
      (mul_le_mul_left _ (pw_le_pw_exp (Common.one_le_succ _) hi'))
      (profile_at _ _ _ _ _ _ old hi')
  have row := quotient_row_bound P Q H dP dQ dH V M D K E e hP hQ hV he hRec previous
  have size : (le e K :: Γ) ⊢[PRAAx] le A E := le_congr (Common.mul_one_right A) (.eqRefl _)
    (mul_le_mul_left A (pw_one_le (Common.one_le_succ _) r))
  have pad : (le e K :: Γ) ⊢[PRAAx] le (D*(M+e*(E*M))) (A*pw B e) := by
    have grow := add_le_add₂ size (mul_le_mul_right (A*E) he)
    have eB : (le e K :: Γ) ⊢[PRAAx] E+K*(A*E) ≐ A*pw B e :=
      (show (le e K :: Γ) ⊢[PRAAx] E+K*(A*E) ≐ A*(pw B r*B) from by unfold E B; ipra_ring).eqTrans
        (congrMul (.eqRefl _) (pw_succ B r).eqSymm)
    exact le_congr (by unfold A e; ipra_ring) eB grow
  exact bounded_radius_mono_same (le_refl one) pad row

/-- Every derivative order up to the checked Taylor cutoff has an
explicit coefficient budget from the triangular quotient identity. -/
theorem quotient_coefficients_bounded (P Q H dP dQ dH V M D K e : PTm n)
    (hP : Γ ⊢[PRAAx] coefficientBounds P dP M K) (hQ : Γ ⊢[PRAAx] coefficientBounds Q dQ M K)
    (hV : Γ ⊢[PRAAx] bounded V D one) (hRec : Γ ⊢[PRAAx] quotientRecursion P Q H dP dQ dH V K)
    (he : Γ ⊢[PRAAx] le e K) :
    Γ ⊢[PRAAx] bounded (exponentCoefficient H dH e) ((D*M)*pw (succ (K*(D*M))) e) one := by
  let A := D*M
  let B := succ (K*A)
  let Inv : Fm PTm (n+1) := law (Syn.shift H) (Syn.shift dH) (Syn.shift A) (Syn.shift B) (Syn.shift K) (var 0)
  let S := BFm.imp (.le (var 0) (Syn.shift K))
    (profileSyntax (Syn.shift H) (Syn.shift dH) (Syn.shift A) (Syn.shift B) (var 0))
  have f : formula S = Inv := by simp only [S,Inv,formula,profile_formula,law,BFm.le,le]
  have base : Γ ⊢[PRAAx] law H dH A B K zero := by
    have row := quotient_row_bound P Q H dP dQ dH V M D K A zero hP hQ hV (zero_le K) hRec
      (by ipra_enter [hi]; exact lt_zero_absurd _ hi)
    have e₀ : Γ ⊢[PRAAx] D*(M+zero*(A*M)) ≐ A*pw B zero :=
      (show Γ ⊢[PRAAx] D*(M+zero*(A*M)) ≐ A from by unfold A; ipra_ring).eqTrans
        ((congrMul (.eqRefl _) (pw_zero B)).eqTrans (Common.mul_one_right A)).eqSymm
    exact .impI ((profile_zero H dH A B (bound_congr (.eqRefl _) e₀ (.eqRefl _) row)).wk)
  have all : Γ ⊢[PRAAx] .all Inv := by
    refine Foundations.BoundedSyntaxInduction.induction_of_formula S f ?_ ?_
    · simpa only [Inv,subst_law,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift] using base
    · simpa only [Inv, subst_law, Syn.subst_var, Syn.repl_zero, subst_repl_shift] using
        step1_of_all (by
          ipra_enter [prev] with [hP, hQ, hV, hRec] using
            [Inv, A, B, subst_law, subst_coefficientBounds, subst_quotientRecursion, one]
          exact law_step _ _ _ _ _ _ _ _ _ _ _ hP hQ hV hRec prev)
  have atE : Γ ⊢[PRAAx] profile H dH A B e := by
    ipra_elim all at e with [he] using [Inv, subst_law, law]
  exact profile_at _ _ _ _ _ _ atE (le_refl e)

/-- The exact coefficient identity `Q*H = P` through the retained degree. -/
def productJet (P Q H dP dQ dH K : PTm n) : Fm PTm n :=
  .all (lt (var 0) (succ (Syn.shift K)) ⟶
    exponentCoefficient (Syn.shift P) (Syn.shift dP) (var 0) ≐
      exponentCoefficient (product (Syn.shift H) (Syn.shift Q) (Syn.shift dH) (Syn.shift dQ))
        (Syn.shift dH+Syn.shift dQ) (var 0))

/-- Read the triangular recurrence directly from the exact product on the
given coefficient tables and the center's normalized reciprocal. -/
theorem recursion_of_product_jet (P Q H dP dQ dH K D : PTm n)
    (hLen : Γ ⊢[PRAAx] length H ≐ succ dH) (hCan : Γ ⊢[PRAAx] canonicalCoefficients H)
    (hQ : Γ ⊢[PRAAx] le K dQ) (hH : Γ ⊢[PRAAx] le K dH)
    (hD : Γ ⊢[PRAAx] le one D) (h₀ : Γ ⊢[PRAAx] lower (exponentCoefficient Q dQ zero) one D)
    (h : Γ ⊢[PRAAx] productJet P Q H dP dQ dH K) :
    Γ ⊢[PRAAx] quotientRecursion P Q H dP dQ dH (reciprocal (exponentCoefficient Q dQ zero)) K := by
  unfold quotientRecursion
  ipra_enter [hi] with [hLen, hCan, hQ, hH, hD, h₀] using
    [LeanProofs.IPRA.Foundations.SequenceComposition.subst_length,
     GaussianRationalSyntheticDivision.subst_canonicalCoefficients,
     GaussianRationalLowerBounds.subst_lower, GaussianRationalReciprocal.subst_reciprocal, one]
  let i : PTm (n+1) := var 0
  let Q₀ := exponentCoefficient (Syn.shift Q) (Syn.shift dQ) zero
  let Hᵢ := exponentCoefficient (Syn.shift H) (Syn.shift dH) i
  let A := priorSum (Syn.shift Q) (Syn.shift dQ) (Syn.shift H) (Syn.shift dH) i
  let V := reciprocal Q₀
  have gate := (succ_monus_succ _ _).eqSymm.eqTrans hi
  have hQ' := le_trans gate hQ
  have hH' := le_trans gate hH
  have q0 := GaussianRationalPolynomialExponentialStability.exponent_congr (Γ := lt i (succ (Syn.shift K)) :: Γ.map Fm.shift)
    (.eqRefl (Syn.shift Q)) (.eqRefl (Syn.shift dQ)) (monus_self i)
  have clear := (product_exponent (Syn.shift H) (Syn.shift Q) (Syn.shift dH) (Syn.shift dQ) i hH' hQ').eqTrans
    ((cauchy_to_prior (Syn.shift Q) (Syn.shift dQ) (Syn.shift H) (Syn.shift dH) i hQ' hH').eqTrans
      ((GaussianRationalFiniteSum.sum_succ priorBody i (data (Syn.shift Q) (Syn.shift H) (Syn.shift dQ) (Syn.shift dH) i)).eqTrans
      (qadd_congr (.eqRefl _) ((prior_at (Syn.shift Q) (Syn.shift dQ) (Syn.shift H) (Syn.shift dH) i i).eqTrans
        (qmul_congr (.eqRefl _) q0)))))
  have step := (h.allOpen.wk.impE hi).eqTrans clear
  have left := (qsub_congr step (.eqRefl _)).eqTrans
    (qadd_sub_cancel A (qmul Hᵢ Q₀) (GaussianRationalHorner.qmul_canonical _ _))
  have inv := reciprocal_identity_of_lower Q₀ one (Syn.shift D) (le_refl _) hD h₀
  have canonical := GaussianRationalPolynomialExponentialCoefficients.exponent_canonical
    (Syn.shift H) (Syn.shift dH) i hCan hLen
  exact ((qmul_congr (.eqRefl V) left).eqTrans
    ((GaussianRationalPowerAlgebra.qmul_commutative V _).eqTrans
      ((GaussianReciprocalHorner.qmul_associative Hᵢ Q₀ V).eqTrans
        ((qmul_congr (.eqRefl _) inv).eqTrans (GaussianReciprocalHorner.qmul_one_right Hᵢ canonical))))).eqSymm

/-- The arbitrary-order derivative readback `e! * H_e` is bounded on an
exact normalized rational Taylor chart. Each table entry is read from
that chart's literal product equation and fixed center margin. -/
theorem quotient_derivative_bound (P Q H dP dQ dH M D K e : PTm n)
    (hP : Γ ⊢[PRAAx] coefficientBounds P dP M K) (hQb : Γ ⊢[PRAAx] coefficientBounds Q dQ M K)
    (hLen : Γ ⊢[PRAAx] length H ≐ succ dH) (hCan : Γ ⊢[PRAAx] canonicalCoefficients H)
    (hQ : Γ ⊢[PRAAx] le K dQ) (hH : Γ ⊢[PRAAx] le K dH)
    (hD : Γ ⊢[PRAAx] le one D) (h₀ : Γ ⊢[PRAAx] lower (exponentCoefficient Q dQ zero) one D)
    (h : Γ ⊢[PRAAx] productJet P Q H dP dQ dH K) (he : Γ ⊢[PRAAx] le e K) :
    Γ ⊢[PRAAx] bounded (natScale (fact e) (exponentCoefficient H dH e))
      (fact e*((D*M)*pw (succ (K*(D*M))) e)) one := by
  let V := reciprocal (exponentCoefficient Q dQ zero)
  have coeff := quotient_coefficients_bounded P Q H dP dQ dH V M D K e hP hQb
    (inverse_bound _ one D (le_refl _) hD h₀) (recursion_of_product_jet P Q H dP dQ dH K D hLen hCan hQ hH hD h₀ h) he
  exact bound_congr (natScale_as_product (fact e) (exponentCoefficient H dH e)).eqSymm (.eqRefl _) (.eqRefl _)
    (bounded_product_one (natural_point_bound _) coeff)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderQuotientJetBound
