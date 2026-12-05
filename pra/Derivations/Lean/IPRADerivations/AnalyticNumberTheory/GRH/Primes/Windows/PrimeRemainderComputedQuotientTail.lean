import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderComputedJet
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianRationalQuotientPerturbation
import IPRADerivations.Analysis.Polynomials.Horner.GaussianContractiveHornerTail
import IPRADerivations.Analysis.RationalArithmetic.Powers.GaussianPowers.GaussianRationalRoundedPower

/-! The exact quotient product identity determines the low coefficients.
Bounds for the two remaining finite tails control the quotient value at
the actual rational query. -/

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderComputedQuotientTail

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length entry_congr)
open GaussianRationalHorner (evaluate horner qmul qzero positive_product horner_canonical)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalReciprocal (reciprocal power bound_congr bounded_product bounded_power bounded_product_one)
open GaussianRationalLowerBounds (lower subst_lower inverse_bound reciprocal_identity_of_lower)
open GaussianRationalSyntheticDivision (canonicalCoefficients qmul_congr)
open GaussianRationalLinearProduct (padded padded_inside padded_outside)
open GaussianRationalPolynomialProduct (product product_length product_lookup product_evaluation subst_product
  contribution contributionBody contribution_inside contribution_outside contribution_body_at)
open GaussianRationalPowerExpansion (terms terms_lookup partialSum subst_terms)
open GaussianRationalLowCoefficientConvolution
  (exponentCoefficient exponent_inside subst_exponentCoefficient)
open GaussianEuclideanResidualRadius (coefficientBounds coefficient_at subst_coefficientBounds)
open GaussianMonicResidualRadius (zero_bounded)
open GaussianCoefficientNameBounds (bounded_radius_mono_one)
open GaussianRationalDistanceOrder (distance_triangle_same distance_symmetric distance_congr)
open GaussianRationalQuotientPerturbation (quotient)
open PrimeRemainderComputedJet (table table_length computed_recursion computed_product_jet)
open PrimeRemainderQuotientJetBound (productJet quotient_coefficients_bounded)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem contractive_tail (C d K u M A B : PTm n)
    (hl : Γ ⊢[PRAAx] length C ≐ succ d) (hC : Γ ⊢[PRAAx] coefficientBounds C M)
    (hk : Γ ⊢[PRAAx] le K d) (half : Γ ⊢[PRAAx] bounded u one two)
    (hB : Γ ⊢[PRAAx] le one B) (hu : Γ ⊢[PRAAx] bounded u A B) :
    Γ ⊢[PRAAx] distanceBounded (evaluate C u) (partialSum C d u (succ K))
      (M*two*pw A (succ K)) (pw B (succ K)) := by
  let j := monus d K
  have hj : Γ ⊢[PRAAx] le j (length C) :=
    le_trans (Common.monus_le_self d K) (le_congr (.eqRefl _) hl.eqSymm (le_succ_self d))
  have v := GaussianContractiveHornerTail.prefix_bound C u M one j hC half hj
  have p := bounded_power u A B (succ K) hB hu
  have b := bounded_product _ _ (M*two) one (pw A (succ K)) (pw B (succ K)) (le_refl _)
    (pw_one_le hB (succ K)) v p
  exact bound_congr (GaussianFiniteLogarithmCompositionTail.tail_identity C d K u hl hk).eqSymm
    (.eqRefl _) (one_mul _) b

private theorem product_contribution_bound (P Q dP dQ i k M U : PTm n)
    (hP : Γ ⊢[PRAAx] coefficientBounds P M) (hQ : Γ ⊢[PRAAx] coefficientBounds Q U)
    (lp : Γ ⊢[PRAAx] length P ≐ succ dP) (lq : Γ ⊢[PRAAx] length Q ≐ succ dQ)
    (hi : Γ ⊢[PRAAx] lt i (succ dP)) :
    Γ ⊢[PRAAx] bounded (contribution P Q dQ k i) (M*U) one := by
  let j := monus k i
  refine .orE (lt_or_le k i) ?_ ?_
  · exact bound_congr (contribution_outside _ _ _ _ _ Prf.hyp0).eqSymm (.eqRefl _) (.eqRefl _)
      (zero_bounded _ _ (le_refl _))
  · let Δ := le i k :: Γ
    have p : Δ ⊢[PRAAx] bounded (entry P i) M one :=
      coefficient_at P M i hP.wk (lt_congr (.eqRefl _) lp.eqSymm.wk hi.wk)
    have q : Δ ⊢[PRAAx] bounded (padded Q (succ dQ) j) U one := by
      refine .orE (lt_or_le j (succ dQ)) ?_ ?_
      · exact bound_congr (padded_inside Q (succ dQ) j Prf.hyp0).eqSymm (.eqRefl _) (.eqRefl _)
          (coefficient_at Q U j hQ.wk.wk (lt_congr (.eqRefl _) lq.eqSymm.wk.wk Prf.hyp0))
      · exact bound_congr (padded_outside Q (succ dQ) j Prf.hyp0).eqSymm (.eqRefl _) (.eqRefl _)
          (zero_bounded _ _ (le_refl _))
    exact bound_congr (contribution_inside _ _ _ _ _ Prf.hyp0).eqSymm (.eqRefl _) (.eqRefl _)
      (bounded_product_one p q)

private theorem product_coefficient_bound (P Q dP dQ k M U : PTm n)
    (lp : Γ ⊢[PRAAx] length P ≐ succ dP) (lq : Γ ⊢[PRAAx] length Q ≐ succ dQ)
    (hp : Γ ⊢[PRAAx] coefficientBounds P M) (hq : Γ ⊢[PRAAx] coefficientBounds Q U)
    (hk : Γ ⊢[PRAAx] le k (dP+dQ)) :
    Γ ⊢[PRAAx] bounded (entry (product P Q dP dQ) k) (succ dP*(M*U)) one := by
  let x := GaussianRationalPolynomialProduct.data P Q dQ k
  have sum := GaussianScalarExponentialProductTail.sum_bound (Γ := Γ) contributionBody (succ dP) x (M*U) one (le_refl _)
    (by
      refine .allI (.impI ?_)
      let sh (t : PTm n) := Syn.shift t
      let i : PTm (n+1) := var 0
      let Δ := lt i (succ (sh dP)) :: Γ.map Fm.shift
      have ls : Δ ⊢[PRAAx] length (sh P) ≐ succ (sh dP) := by
        simpa only [Δ,sh,Fm.shift,Syn.shift,Fm.subst_eq,subst_length,PTm.subst_succ] using lp.shift.wk
      have rs : Δ ⊢[PRAAx] length (sh Q) ≐ succ (sh dQ) := by
        simpa only [Δ,sh,Fm.shift,Syn.shift,Fm.subst_eq,subst_length,PTm.subst_succ] using lq.shift.wk
      have ps : Δ ⊢[PRAAx] coefficientBounds (sh P) (sh M) := by
        simpa only [Δ,sh,Fm.shift,Syn.shift,subst_coefficientBounds] using hp.shift.wk
      have qs : Δ ⊢[PRAAx] coefficientBounds (sh Q) (sh U) := by
        simpa only [Δ,sh,Fm.shift,Syn.shift,subst_coefficientBounds] using hq.shift.wk
      have b := product_contribution_bound (sh P) (sh Q) (sh dP) (sh dQ) i (sh k) (sh M) (sh U)
        ps qs ls rs (Prf.hyp0 : Δ ⊢[PRAAx] lt i (succ (sh dP)))
      have r := contribution_body_at (Γ := Δ) (sh P) (sh Q) (sh dQ) (sh k) i
      simpa only [Δ,sh,i,x,Syn.shift,GaussianRationalPolynomialProduct.subst_data,PTm.subst_mul,PTm.subst_succ,PTm.subst_zero] using
        bound_congr r.eqSymm (.eqRefl _) (.eqRefl _) b)
  exact bound_congr (product_lookup P Q dP dQ k hk).eqSymm (.eqRefl _) (.eqRefl _) sum

private theorem product_bounds (P Q dP dQ M U : PTm n)
    (lp : Γ ⊢[PRAAx] length P ≐ succ dP) (lq : Γ ⊢[PRAAx] length Q ≐ succ dQ)
    (hp : Γ ⊢[PRAAx] coefficientBounds P M) (hq : Γ ⊢[PRAAx] coefficientBounds Q U) :
    Γ ⊢[PRAAx] coefficientBounds (product P Q dP dQ) (succ dP*(M*U)) := by
  refine .allI (.impI ?_)
  let sh (t : PTm n) := Syn.shift t
  let i : PTm (n+1) := var 0
  let Δ := lt i (length (product (sh P) (sh Q) (sh dP) (sh dQ))) :: Γ.map Fm.shift
  have ls : Δ ⊢[PRAAx] length (sh P) ≐ succ (sh dP) := by
    simpa only [Δ,sh,Fm.shift,Syn.shift,Fm.subst_eq,subst_length,PTm.subst_succ] using lp.shift.wk
  have rs : Δ ⊢[PRAAx] length (sh Q) ≐ succ (sh dQ) := by
    simpa only [Δ,sh,Fm.shift,Syn.shift,Fm.subst_eq,subst_length,PTm.subst_succ] using lq.shift.wk
  have ps : Δ ⊢[PRAAx] coefficientBounds (sh P) (sh M) := by
    simpa only [Δ,sh,Fm.shift,Syn.shift,subst_coefficientBounds] using hp.shift.wk
  have qs : Δ ⊢[PRAAx] coefficientBounds (sh Q) (sh U) := by
    simpa only [Δ,sh,Fm.shift,Syn.shift,subst_coefficientBounds] using hq.shift.wk
  have hi : Δ ⊢[PRAAx] le i (sh dP+sh dQ) := Order.le_of_lt_succ
    (lt_congr (.eqRefl _) (product_length _ _ _ _) Prf.hyp0)
  simpa only [Δ,sh,i,Syn.shift,subst_product,PTm.subst_mul,PTm.subst_succ,PTm.subst_zero] using
    product_coefficient_bound (sh P) (sh Q) (sh dP) (sh dQ) i (sh M) (sh U) ls rs ps qs hi

private theorem source_jet_bounds (P d M K : PTm n)
    (hL : Γ ⊢[PRAAx] length P ≐ succ d) (hp : Γ ⊢[PRAAx] coefficientBounds P M)
    (hk : Γ ⊢[PRAAx] le K d) : Γ ⊢[PRAAx] PrimeRemainderQuotientJetBound.coefficientBounds P d M K := by
  refine .allI (.impI ?_)
  let sh (t : PTm n) := Syn.shift t
  let i : PTm (n+1) := var 0
  let Δ := lt i (succ (sh K)) :: Γ.map Fm.shift
  have ls : Δ ⊢[PRAAx] length (sh P) ≐ succ (sh d) := by
    simpa only [Δ,sh,Fm.shift,Syn.shift,Fm.subst_eq,subst_length,PTm.subst_succ] using hL.shift.wk
  have ps : Δ ⊢[PRAAx] coefficientBounds (sh P) (sh M) := by
    simpa only [Δ,sh,Fm.shift,Syn.shift,subst_coefficientBounds] using hp.shift.wk
  have ei : Δ ⊢[PRAAx] le i (sh d) := le_trans (Order.le_of_lt_succ Prf.hyp0) (Order.shift_le hk).wk
  have orig : Δ ⊢[PRAAx] lt (monus (sh d) i) (length (sh P)) :=
    lt_congr (.eqRefl _) ls.eqSymm (Common.lt_succ_of_le (Common.monus_le_self _ _))
  exact bound_congr (exponent_inside _ _ _ ei).eqSymm (.eqRefl _) (.eqRefl _)
    (coefficient_at _ _ _ ps orig)

def tableCap (M D K : PTm n) : PTm n := (D*M)*pw (succ (K*(D*M))) K

ipra_subst tableCap

private theorem stored_jet_row (P Q dP dQ M D K i : PTm n)
    (hP : Γ ⊢[PRAAx] PrimeRemainderQuotientJetBound.coefficientBounds P dP M K)
    (hQ : Γ ⊢[PRAAx] PrimeRemainderQuotientJetBound.coefficientBounds Q dQ M K)
    (hD : Γ ⊢[PRAAx] le one D) (h₀ : Γ ⊢[PRAAx] lower (exponentCoefficient Q dQ zero) one D)
    (hi : Γ ⊢[PRAAx] le i (pred (succ K))) :
    let V := reciprocal (exponentCoefficient Q dQ zero)
    let H := table P Q dP dQ V (succ K)
    Γ ⊢[PRAAx] bounded (entry H i) (tableCap M D K) one := by
  intro V H
  let d := pred (succ K)
  let j := monus d i
  have jd : Γ ⊢[PRAAx] le j d := Common.monus_le_self _ _
  have jk := le_congr (.eqRefl j) (pred_succ K) jd
  have r := quotient_coefficients_bounded P Q H dP dQ d V M D K j hP hQ
    (inverse_bound _ one D (le_refl _) hD h₀) (computed_recursion P Q dP dQ V K) jk
  have dec : Γ ⊢[PRAAx] monus d j ≐ i :=
    (congrMonus (eq_add_of_le hi) (.eqRefl j)).eqTrans (add_monus _ _)
  have v := (exponent_inside H d j jd).eqTrans (entry_congr (.eqRefl _) dec)
  have size := Common.mul_le_mul (le_refl (D*M)) (pw_le_pw_exp (Common.one_le_succ (K*(D*M))) jk)
  exact bound_congr v (.eqRefl _) (.eqRefl _) (bounded_radius_mono_one size r)

private theorem computed_table_bounds (P Q dP dQ M D K : PTm n)
    (hP : Γ ⊢[PRAAx] PrimeRemainderQuotientJetBound.coefficientBounds P dP M K)
    (hQ : Γ ⊢[PRAAx] PrimeRemainderQuotientJetBound.coefficientBounds Q dQ M K)
    (hD : Γ ⊢[PRAAx] le one D) (h₀ : Γ ⊢[PRAAx] lower (exponentCoefficient Q dQ zero) one D) :
    let V := reciprocal (exponentCoefficient Q dQ zero)
    let H := table P Q dP dQ V (succ K)
    Γ ⊢[PRAAx] coefficientBounds H (tableCap M D K) := by
  intro V H
  refine .allI (.impI ?_)
  let sh (t : PTm n) := Syn.shift t
  let i : PTm (n+1) := var 0
  let Δ := lt i (length (sh H)) :: Γ.map Fm.shift
  have ps : Δ ⊢[PRAAx] PrimeRemainderQuotientJetBound.coefficientBounds (sh P) (sh dP) (sh M) (sh K) := by
    simpa only [Δ,sh,Fm.shift,Syn.shift,PrimeRemainderQuotientJetBound.subst_coefficientBounds] using hP.shift.wk
  have qs : Δ ⊢[PRAAx] PrimeRemainderQuotientJetBound.coefficientBounds (sh Q) (sh dQ) (sh M) (sh K) := by
    simpa only [Δ,sh,Fm.shift,Syn.shift,PrimeRemainderQuotientJetBound.subst_coefficientBounds] using hQ.shift.wk
  have floor : Δ ⊢[PRAAx] lower (exponentCoefficient (sh Q) (sh dQ) zero) one (sh D) := by
    simpa only [Δ,sh,Fm.shift,Syn.shift,GaussianRationalLowerBounds.subst_lower,subst_exponentCoefficient,
      PTm.subst_succ,PTm.subst_zero] using h₀.shift.wk
  have ls : Δ ⊢[PRAAx] length (sh H) ≐ succ (sh K) := by
    have raw : Γ ⊢[PRAAx] length H ≐ succ K := table_length P Q dP dQ V (succ K)
    simpa only [Δ,sh,Fm.shift,Syn.shift,Fm.subst_eq,subst_length,PTm.subst_succ] using raw.shift.wk
  have hi : Δ ⊢[PRAAx] le i (pred (succ (sh K))) :=
    le_congr (.eqRefl _) (pred_succ _).eqSymm (Order.le_of_lt_succ (lt_congr (.eqRefl _) ls Prf.hyp0))
  simpa only [Δ,sh,i,H,V,Syn.shift,subst_tableCap,PrimeRemainderComputedJet.subst_table,
      GaussianRationalReciprocal.subst_reciprocal,subst_exponentCoefficient,PTm.subst_zero,PTm.subst_succ] using
    stored_jet_row (sh P) (sh Q) (sh dP) (sh dQ) (sh M) (sh D) (sh K) i ps qs (Order.shift_one_le hD).wk floor hi


private theorem product_jet_prefix (P Q H dP dQ dH K u : PTm n)
    (hp : Γ ⊢[PRAAx] le K dP) (hq : Γ ⊢[PRAAx] le K dQ)
    (h : Γ ⊢[PRAAx] productJet P Q H dP dQ dH K) :
    Γ ⊢[PRAAx] partialSum P dP u (succ K) ≐ partialSum (product H Q dH dQ) (dH+dQ) u (succ K) := by
  let S := product H Q dH dQ
  refine GaussianRationalSumSegments.prefix_entries_congr (terms P dP u) (terms S (dH+dQ) u)
    (succ K) (succ K) (.allI (.impI ?_)) (le_refl _)
  let sh (t : PTm n) := Syn.shift t
  let i : PTm (n+1) := var 0
  let Δ := lt i (succ (sh K)) :: Γ.map Fm.shift
  let s := product (sh H) (sh Q) (sh dH) (sh dQ)
  have hI : Δ ⊢[PRAAx] le i (sh K) := Order.le_of_lt_succ Prf.hyp0
  have hP := le_trans hI (Order.shift_le hp).wk
  have hS := le_trans (le_trans hI (Order.shift_le hq).wk) (le_add_left (sh dQ) (sh dH))
  have same : Δ ⊢[PRAAx] exponentCoefficient (sh P) (sh dP) i ≐ exponentCoefficient s (sh dH+sh dQ) i :=
    Prf.impE h.allOpen.wk Prf.hyp0
  have read : Δ ⊢[PRAAx] entry (sh P) (monus (sh dP) i) ≐ entry s (monus (sh dH+sh dQ) i) :=
    (exponent_inside _ _ _ hP).eqSymm.eqTrans (same.eqTrans (exponent_inside _ _ _ hS))
  have both := (terms_lookup (sh P) (sh dP) (sh u) i hP).eqTrans
    ((qmul_congr read (.eqRefl (power (sh u) i))).eqTrans (terms_lookup s (sh dH+sh dQ) (sh u) i hS).eqSymm)
  simpa only [Δ,i,s,S,sh,Syn.shift,subst_terms,subst_product,PTm.subst_succ,PTm.subst_add] using both

def quotientTable (P Q dP dQ K : PTm n) : PTm n :=
  table P Q dP dQ (reciprocal (exponentCoefficient Q dQ zero)) (succ K)

theorem quotient_table_length (P Q dP dQ K : PTm n) :
    Γ ⊢[PRAAx] length (quotientTable P Q dP dQ K) ≐ succ (pred (succ K)) :=
  (table_length P Q dP dQ _ (succ K)).eqTrans (congrSucc (pred_succ K).eqSymm)

/-- Bound the actual stored quotient coefficients by the original
coefficient cap and center separation, uniformly over the evaluation point. -/
theorem quotient_table_bounds (P Q dP dQ M D K : PTm n)
    (lp : Γ ⊢[PRAAx] length P ≐ succ dP) (lq : Γ ⊢[PRAAx] length Q ≐ succ dQ)
    (hp : Γ ⊢[PRAAx] coefficientBounds P M) (hq : Γ ⊢[PRAAx] coefficientBounds Q M)
    (kp : Γ ⊢[PRAAx] le K dP) (kq : Γ ⊢[PRAAx] le K dQ)
    (hD : Γ ⊢[PRAAx] le one D) (h₀ : Γ ⊢[PRAAx] lower (exponentCoefficient Q dQ zero) one D) :
    Γ ⊢[PRAAx] coefficientBounds (quotientTable P Q dP dQ K) (tableCap M D K) :=
  computed_table_bounds P Q dP dQ M D K (source_jet_bounds P dP M K lp hp kp)
    (source_jet_bounds Q dQ M K lq hq kq) hD h₀

def tailCap (M D D' K A : PTm n) : PTm n :=
  D'*(two*(M+succ (pred (succ K))*(tableCap M D K*M))*pw A (succ K))

/-- The actual quotient and its actual degree-K computed Taylor truncation
differ by an explicit order-(K+1) bound at the rational sample. -/
theorem computed_quotient_tail (P Q dP dQ K u M D D' A B : PTm n)
    (lp : Γ ⊢[PRAAx] length P ≐ succ dP) (lq : Γ ⊢[PRAAx] length Q ≐ succ dQ)
    (hp : Γ ⊢[PRAAx] coefficientBounds P M) (hq : Γ ⊢[PRAAx] coefficientBounds Q M)
    (hc : Γ ⊢[PRAAx] canonicalCoefficients P)
    (kp : Γ ⊢[PRAAx] le K dP) (kq : Γ ⊢[PRAAx] le K dQ)
    (hD : Γ ⊢[PRAAx] le one D) (hD' : Γ ⊢[PRAAx] le one D')
    (h₀ : Γ ⊢[PRAAx] lower (exponentCoefficient Q dQ zero) one D)
    (hSample : Γ ⊢[PRAAx] lower (evaluate Q u) one D')
    (hB : Γ ⊢[PRAAx] le one B) (half : Γ ⊢[PRAAx] bounded u one two)
    (hu : Γ ⊢[PRAAx] bounded u A B) :
    Γ ⊢[PRAAx] distanceBounded (quotient (evaluate P u) (evaluate Q u))
      (evaluate (quotientTable P Q dP dQ K) u) (tailCap M D D' K A) (pw B (succ K)) := by
  let H := quotientTable P Q dP dQ K
  let d := pred (succ K)
  let S := product H Q d dQ
  let U := succ d*(tableCap M D K*M)
  let F := pw A (succ K)
  let E := pw B (succ K)
  let R := reciprocal (evaluate Q u)
  let v := evaluate H u
  have lh : Γ ⊢[PRAAx] length H ≐ succ d := quotient_table_length _ _ _ _ _
  have ls := product_length (Γ := Γ) H Q d dQ
  have upper : Γ ⊢[PRAAx] le K (d+dQ) := le_trans kq (le_add_left dQ d)
  have hE : Γ ⊢[PRAAx] le one E := pw_one_le hB _
  have hH : Γ ⊢[PRAAx] coefficientBounds H (tableCap M D K) :=
    quotient_table_bounds P Q dP dQ M D K lp lq hp hq kp kq hD h₀
  have hS : Γ ⊢[PRAAx] coefficientBounds S U := product_bounds H Q d dQ _ M lh lq hH hq
  have hProd : Γ ⊢[PRAAx] productJet P Q H dP dQ d K :=
    computed_product_jet P Q dP dQ K D lp hc kq hD h₀
  have low := product_jet_prefix P Q H dP dQ d K u kp kq hProd
  have left := contractive_tail P dP K u M A B lp hp kp half hB hu
  have right := contractive_tail S (d+dQ) K u U A B ls hS upper half hB hu
  have tail : Γ ⊢[PRAAx] distanceBounded (evaluate P u) (evaluate S u) (M*two*F+U*two*F) E :=
    distance_triangle_same _ _ _ _ _ _ hE (distance_congr (.eqRefl _) low (.eqRefl _) (.eqRefl _) left)
      (distance_symmetric _ _ _ _ hE right)
  have recover : Γ ⊢[PRAAx] qmul (evaluate Q u) R ≐ GaussianRationalReciprocal.qone :=
    reciprocal_identity_of_lower _ one D' (le_refl _) hD' hSample
  have exactValue : Γ ⊢[PRAAx] qmul R (evaluate S u) ≐ v :=
    (GaussianRationalPowerAlgebra.qmul_commutative R _).eqTrans
      ((qmul_congr (product_evaluation H Q d dQ u lh lq) (.eqRefl R)).eqTrans
        ((GaussianReciprocalHorner.qmul_associative v (evaluate Q u) R).eqTrans
          ((qmul_congr (.eqRefl _) recover).eqTrans (GaussianReciprocalHorner.qmul_one_right v (horner_canonical _ _ _)))))
  have e := GaussianRationalRoundedPower.distance_mul_left_one hE (inverse_bound _ one D' (le_refl _) hD' hSample) tail
  exact distance_congr (GaussianRationalPowerAlgebra.qmul_commutative R _) exactValue
    (by dsimp only [tailCap,U,F]; ipra_ring) (.eqRefl E) e

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderComputedQuotientTail
