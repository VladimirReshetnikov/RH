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
open GaussianRationalHorner (qadd qmul)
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
  have r : Γ ⊢[PRAAx] lt e (succ K) ⟶ bounded (exponentCoefficient C d e) M one := by
    simpa only [coefficientBounds,Fm.subst_imp,subst_lt,subst_bounded,subst_exponentCoefficient,
      PTm.subst_succ,PTm.subst_zero,one,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift] using h.allE e
  exact .impE r (Common.lt_succ_of_le he)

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
  have eq : Γ ⊢[PRAAx] lt e (succ K) ⟶ exponentCoefficient H dH e ≐
      qmul V (qsub (exponentCoefficient P dP e) (priorSum Q dQ H dH e)) := by
    simpa only [quotientRecursion,Fm.subst_imp,Fm.subst_eq,subst_lt,subst_exponentCoefficient,subst_priorSum,
      GaussianRationalHorner.subst_qmul,GaussianRationalMetric.subst_qsub,PTm.subst_succ,
      Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift] using hH.allE e
  let x := data Q H dQ dH e
  have pr : Γ ⊢[PRAAx] bounded (priorSum Q dQ H dH e) (e*(A*M)) one := by
    refine sum_bound priorBody e x (A*M) one (le_refl _) (.allI (.impI ?_))
    let i : PTm (n+1) := var 0
    let Δ := lt i (Syn.shift e) :: Γ.map Fm.shift
    have qShift : Γ.map Fm.shift ⊢[PRAAx] coefficientBounds (Syn.shift Q) (Syn.shift dQ)
        (Syn.shift M) (Syn.shift K) := by
      simpa only [Fm.shift,Syn.shift,subst_coefficientBounds] using hQ.shift
    have prev : Δ ⊢[PRAAx] bounded (exponentCoefficient (Syn.shift H) (Syn.shift dH) i) (Syn.shift A) one :=
      .impE hold.allOpen.wk Prf.hyp0
    have upper : Δ ⊢[PRAAx] le (monus (Syn.shift e) i) (Syn.shift K) :=
      le_trans (Common.monus_le_self _ _) (Order.shift_le he).wk
    have fresh := at_coefficient _ _ _ _ _ qShift.wk upper
    have row := bounded_product_one prev fresh
    have exactRow := prior_at (Γ := Δ) (Syn.shift Q) (Syn.shift dQ) (Syn.shift H) (Syn.shift dH) (Syn.shift e) i
    simpa only [Δ,i,x,Syn.shift,subst_data,PTm.subst_mul,one,PTm.subst_succ,PTm.subst_zero] using
      bound_congr exactRow.eqSymm (.eqRefl _) (.eqRefl _) row
  exact bound_congr (Prf.impE eq (Common.lt_succ_of_le he)).eqSymm (.eqRefl _) (.eqRefl _)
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
  have step : Γ ⊢[PRAAx] lt i (succ r) ⟶ bounded (exponentCoefficient H d i) (A*pw B i) one := by
    simpa only [profile,Fm.subst_imp,subst_lt,subst_bounded,subst_exponentCoefficient,PTm.subst_mul,subst_ap2,
      PTm.subst_zero,PTm.subst_succ,one,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift] using h.allE i
  exact .impE step (Common.lt_succ_of_le hi)

private theorem profile_zero (H d A B : PTm n)
    (h : Γ ⊢[PRAAx] bounded (exponentCoefficient H d zero) (A*pw B zero) one) :
    Γ ⊢[PRAAx] profile H d A B zero := by
  refine .allI ?_
  rw [show Syn.shift (zero : PTm n) = zero by simp [Syn.shift]]
  refine .impI ?_
  let i : PTm (n+1) := var 0
  let Δ := lt i (succ zero) :: Γ.map Fm.shift
  have hi : Δ ⊢[PRAAx] i ≐ zero := le_antisymm ((succ_monus_succ _ _).eqSymm.eqTrans Prf.hyp0) (zero_le _)
  have hs : Δ ⊢[PRAAx] bounded (exponentCoefficient (Syn.shift H) (Syn.shift d) zero)
      (Syn.shift A*pw (Syn.shift B) zero) one := by
    simpa only [Δ,Fm.shift,Syn.shift,subst_bounded,subst_exponentCoefficient,PTm.subst_mul,subst_ap2,
      PTm.subst_succ,PTm.subst_zero,one] using h.shift.wk
  have e := GaussianRationalPolynomialExponentialStability.exponent_congr (.eqRefl (Syn.shift H)) (.eqRefl (Syn.shift d)) hi.eqSymm
  exact bound_congr e (congrMul (.eqRefl _) (congrAp2 powF hi.eqSymm (.eqRefl _))) (.eqRefl _) hs

private theorem profile_extend (H d A B r : PTm n) (old : Γ ⊢[PRAAx] profile H d A B r)
    (next : Γ ⊢[PRAAx] bounded (exponentCoefficient H d (succ r)) (A*pw B (succ r)) one) :
    Γ ⊢[PRAAx] profile H d A B (succ r) := by
  refine .allI (.impI ?_)
  let i : PTm (n+1) := var 0
  let R := Syn.shift r
  let Δ := lt i (succ (succ R)) :: Γ.map Fm.shift
  have hi : Δ ⊢[PRAAx] le i (succ R) := (succ_monus_succ _ _).eqSymm.eqTrans Prf.hyp0
  have hs : Δ ⊢[PRAAx] profile (Syn.shift H) (Syn.shift d) (Syn.shift A) (Syn.shift B) R := by
    simpa only [Δ,R,Fm.shift,Syn.shift,subst_profile] using old.shift.wk
  have hn : Δ ⊢[PRAAx] bounded (exponentCoefficient (Syn.shift H) (Syn.shift d) (succ R))
      (Syn.shift A*pw (Syn.shift B) (succ R)) one := by
    simpa only [Δ,R,Fm.shift,Syn.shift,subst_bounded,subst_exponentCoefficient,PTm.subst_mul,subst_ap2,
      PTm.subst_succ,PTm.subst_zero,one] using next.shift.wk
  refine .orE (lt_or_eq_of_le hi) ?_ ?_
  · exact profile_at _ _ _ _ _ _ hs.wk ((succ_monus_succ _ _).eqSymm.eqTrans Prf.hyp0)
  · exact bound_congr (GaussianRationalPolynomialExponentialStability.exponent_congr (.eqRefl _) (.eqRefl _) Prf.hyp0.eqSymm)
      (congrMul (.eqRefl _) (congrAp2 powF Prf.hyp0.eqSymm (.eqRefl _))) (.eqRefl _) hn.wk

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
  let Δ := le e K :: Γ
  refine .impI ?_
  have he : Δ ⊢[PRAAx] le e K := Prf.hyp0
  have old : Δ ⊢[PRAAx] profile H dH A B r := .impE ih.wk (le_trans (le_succ_self r) he)
  refine profile_extend H dH A B r old ?_
  have oldShift : Δ.map Fm.shift ⊢[PRAAx] profile (Syn.shift H) (Syn.shift dH) (Syn.shift A) (Syn.shift B) (Syn.shift r) := by
    simpa only [Fm.shift,Syn.shift,subst_profile] using old.shift
  have previous : Δ ⊢[PRAAx] .all (lt (var 0) (Syn.shift e) ⟶
      bounded (exponentCoefficient (Syn.shift H) (Syn.shift dH) (var 0)) (Syn.shift E) one) := by
    refine .allI ?_
    rw [show Syn.shift e = succ (Syn.shift r) by simp [e,Syn.shift]]
    refine .impI ?_
    let i : PTm (n+1) := var 0
    let Δ' := lt i (succ (Syn.shift r)) :: Δ.map Fm.shift
    have hi : Δ' ⊢[PRAAx] le i (Syn.shift r) := (succ_monus_succ i (Syn.shift r)).eqSymm.eqTrans Prf.hyp0
    have p := profile_at _ _ _ _ _ _ oldShift.wk hi
    have b : Δ' ⊢[PRAAx] le one (Syn.shift B) :=
      (Order.shift_one_le (show Δ ⊢[PRAAx] le one B from Common.one_le_succ _)).wk
    simpa only [Δ',i,E,Syn.shift,PTm.subst_mul,subst_ap2] using
      bounded_radius_mono_same (le_refl one) (mul_le_mul_left (Syn.shift A) (pw_le_pw_exp b hi)) p
  have row := quotient_row_bound P Q H dP dQ dH V M D K E e hP.wk hQ.wk hV.wk he hRec.wk previous
  have size : Δ ⊢[PRAAx] le A E := le_congr (Common.mul_one_right A) (.eqRefl _)
    (mul_le_mul_left A (pw_one_le (Common.one_le_succ _) r))
  have pad : Δ ⊢[PRAAx] le (D*(M+e*(E*M))) (A*pw B e) := by
    have grow := add_le_add₂ size (mul_le_mul_right (A*E) he)
    have eB : Δ ⊢[PRAAx] E+K*(A*E) ≐ A*pw B e := by
      refine (show Δ ⊢[PRAAx] E+K*(A*E) ≐ A*(pw B r*B) from by unfold E B; ipra_ring).eqTrans ?_
      exact congrMul (.eqRefl _) (pw_succ B r).eqSymm
    exact le_congr (by unfold A; ipra_ring) eB grow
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
      (.allI (by
        rw [show Syn.shift (zero : PTm n) = zero by simp [Syn.shift]]
        exact .impI (lt_zero_absurd _ Prf.hyp0)))
    have e₀ : Γ ⊢[PRAAx] D*(M+zero*(A*M)) ≐ A*pw B zero :=
      (show Γ ⊢[PRAAx] D*(M+zero*(A*M)) ≐ A from by unfold A; ipra_ring).eqTrans
        ((congrMul (.eqRefl _) (pw_zero B)).eqTrans (Common.mul_one_right A)).eqSymm
    exact .impI ((profile_zero H dH A B (bound_congr (.eqRefl _) e₀ (.eqRefl _) row)).wk)
  have all : Γ ⊢[PRAAx] .all Inv := by
    refine Foundations.BoundedSyntaxInduction.induction_of_formula S f ?_ ?_
    · simpa only [Inv,subst_law,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift] using base
    · let Δ := Inv :: Γ.map Fm.shift
      have hp : Δ ⊢[PRAAx] coefficientBounds (Syn.shift P) (Syn.shift dP) (Syn.shift M) (Syn.shift K) := by
        simpa only [Δ,Fm.shift,Syn.shift,subst_coefficientBounds] using hP.shift.wk
      have hq : Δ ⊢[PRAAx] coefficientBounds (Syn.shift Q) (Syn.shift dQ) (Syn.shift M) (Syn.shift K) := by
        simpa only [Δ,Fm.shift,Syn.shift,subst_coefficientBounds] using hQ.shift.wk
      have hv : Δ ⊢[PRAAx] bounded (Syn.shift V) (Syn.shift D) one := by
        simpa only [Δ,Fm.shift,Syn.shift,subst_bounded,one,PTm.subst_succ,PTm.subst_zero] using hV.shift.wk
      have hr : Δ ⊢[PRAAx] quotientRecursion (Syn.shift P) (Syn.shift Q) (Syn.shift H)
          (Syn.shift dP) (Syn.shift dQ) (Syn.shift dH) (Syn.shift V) (Syn.shift K) := by
        simpa only [Δ,Fm.shift,Syn.shift,subst_quotientRecursion] using hRec.shift.wk
      have prev : Δ ⊢[PRAAx] law (Syn.shift H) (Syn.shift dH) (Syn.shift D*Syn.shift M)
          (succ (Syn.shift K*(Syn.shift D*Syn.shift M))) (Syn.shift K) (var 0) := by
        simpa only [Δ,Inv,A,B,Syn.shift,PTm.subst_mul,PTm.subst_succ] using (Prf.hyp0 : Δ ⊢[PRAAx] Inv)
      have res : Δ ⊢[PRAAx] law (Syn.shift H) (Syn.shift dH) (Syn.shift A) (Syn.shift B) (Syn.shift K)
          (succ (var 0)) := by
        simpa only [A,B,Syn.shift,PTm.subst_mul,PTm.subst_succ] using
          law_step _ _ _ _ _ _ _ _ _ _ _ hp hq hv hr prev
      simpa only [Inv,subst_law,Syn.subst_var,Syn.repl_zero,subst_repl_shift] using res
  have atE : Γ ⊢[PRAAx] law H dH A B K e := by
    simpa only [Inv,subst_law,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift] using all.allE e
  exact profile_at _ _ _ _ _ _ (.impE atE he) (le_refl e)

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
  refine .allI (.impI ?_)
  let sh (x : PTm n) := Syn.shift x
  let i : PTm (n+1) := var 0
  let Δ := lt i (succ (sh K)) :: Γ.map Fm.shift
  let Q₀ := exponentCoefficient (sh Q) (sh dQ) zero
  let Hᵢ := exponentCoefficient (sh H) (sh dH) i
  let A := priorSum (sh Q) (sh dQ) (sh H) (sh dH) i
  let V := reciprocal Q₀
  have gate : Δ ⊢[PRAAx] le i (sh K) := (succ_monus_succ _ _).eqSymm.eqTrans Prf.hyp0
  have hQ' : Δ ⊢[PRAAx] le i (sh dQ) := le_trans gate (Order.shift_le hQ).wk
  have hH' : Δ ⊢[PRAAx] le i (sh dH) := le_trans gate (Order.shift_le hH).wk
  have hLen' : Δ ⊢[PRAAx] length (sh H) ≐ succ (sh dH) := by
    simpa only [Δ,sh,Fm.shift,Syn.shift,Fm.subst_eq,LeanProofs.IPRA.Foundations.SequenceComposition.subst_length,
      PTm.subst_succ] using hLen.shift.wk
  have hCan' : Δ ⊢[PRAAx] canonicalCoefficients (sh H) := by
    simpa only [Δ,sh,Fm.shift,Syn.shift,GaussianRationalSyntheticDivision.subst_canonicalCoefficients] using hCan.shift.wk
  have h₀' : Δ ⊢[PRAAx] lower Q₀ one (sh D) := by
    simpa only [Δ,Q₀,sh,Fm.shift,Syn.shift,GaussianRationalLowerBounds.subst_lower,subst_exponentCoefficient,
      one,PTm.subst_zero,PTm.subst_succ] using h₀.shift.wk
  have q0 : Δ ⊢[PRAAx] exponentCoefficient (sh Q) (sh dQ) (monus i i) ≐ Q₀ :=
    GaussianRationalPolynomialExponentialStability.exponent_congr (.eqRefl _) (.eqRefl _) (monus_self i)
  have clear := (product_exponent (sh H) (sh Q) (sh dH) (sh dQ) i hH' hQ').eqTrans
    ((cauchy_to_prior (sh Q) (sh dQ) (sh H) (sh dH) i hQ' hH').eqTrans
      ((GaussianRationalFiniteSum.sum_succ priorBody i (data (sh Q) (sh H) (sh dQ) (sh dH) i)).eqTrans
      (qadd_congr (.eqRefl _) ((prior_at (sh Q) (sh dQ) (sh H) (sh dH) i i).eqTrans
        (qmul_congr (.eqRefl _) q0)))))
  have step := (.impE h.allOpen.wk Prf.hyp0 : Δ ⊢[PRAAx]
    exponentCoefficient (sh P) (sh dP) i ≐
      exponentCoefficient (product (sh H) (sh Q) (sh dH) (sh dQ)) (sh dH+sh dQ) i).eqTrans clear
  have left := (qsub_congr step (.eqRefl _)).eqTrans
    (qadd_sub_cancel A (qmul Hᵢ Q₀) (GaussianRationalHorner.qmul_canonical _ _))
  have inv : Δ ⊢[PRAAx] qmul Q₀ V ≐ qone :=
    reciprocal_identity_of_lower Q₀ one (sh D) (le_refl _) (Order.shift_one_le hD).wk h₀'
  have canonical : Δ ⊢[PRAAx] GaussianRationalHorner.canonical Hᵢ :=
    GaussianRationalPolynomialExponentialCoefficients.exponent_canonical _ _ _ hCan' hLen'
  have result := (qmul_congr (.eqRefl V) left).eqTrans
    ((GaussianRationalPowerAlgebra.qmul_commutative V _).eqTrans
      ((GaussianReciprocalHorner.qmul_associative Hᵢ Q₀ V).eqTrans
        ((qmul_congr (.eqRefl _) inv).eqTrans (GaussianReciprocalHorner.qmul_one_right Hᵢ canonical))))
  simpa only [Δ,i,A,Hᵢ,V,Q₀,sh,Syn.shift,GaussianRationalReciprocal.subst_reciprocal,
    subst_exponentCoefficient,PTm.subst_zero] using result.eqSymm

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
