import IPRADerivations.Analysis.Exponential.FiniteSeries.Products.GaussianScalarExponentialProductLowDegrees
import IPRADerivations.Analysis.Exponential.Estimates.GaussianRationalExponentialTail
import IPRADerivations.Foundations.DyadicGain

/-!
# The tail of the actual rectangular exponential product

The original product buffer reads descending entries with explicit
padding. Its high-degree terms only use coefficient pairs whose
degrees add to the requested exponent. The Euclidean bound iterates
over the original finite sums at both levels. The original factorial
majorants and a computed cutoff make this actual residual as small as
the requested dyadic error on a positive numerical disk.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianScalarExponentialProductTail

open_ipra
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalHornerPerturbation (bounded_sum_same_den)
open GaussianScalarExponentialProductLowDegrees (buffer descending_at product highPart high_part_term
  evaluationData subst_evaluationData)
open GaussianRationalLowCoefficientConvolution (exponentCoefficient exponent_inside)
open GaussianScalarExponentialDiagonal (coefficient)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open Products (fact)
open LeanProofs.IPRA.AnalyticNumberTheory.PhiLower (le_mul_mono)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔟" t:max => Groth.ι (IPRA.Q.mk _ t)

def termsBounded (f : PTm 2) (N x A B : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift N) ⟶ bounded (inst2 f (var 0) (Syn.shift x)) (Syn.shift A) (Syn.shift B))

def prefixBound (f : PTm 2) (N x A B k : PTm n) : Fm PTm n :=
  le k N ⟶ bounded (GaussianRationalFiniteSum.sum f k x) (k*A) B

ipra_subst prefixBound

ipra_subst termsBounded [Syn.shift_subst, Syn.subst_shift]

theorem term_bound_at (f : PTm 2) (N x A B i : PTm n)
    (h : Γ ⊢[PRAAx] termsBounded f N x A B) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] bounded (inst2 f i x) A B :=
  .impE (by simpa [termsBounded] using h.allE i) hi

theorem prefix_step (f : PTm 2) (N x A B k : PTm n) (hB : Γ ⊢[PRAAx] le one B)
    (h : Γ ⊢[PRAAx] termsBounded f N x A B) (hk : Γ ⊢[PRAAx] lt k N)
    (ih : Γ ⊢[PRAAx] prefixBound f N x A B k) :
    Γ ⊢[PRAAx] bounded (GaussianRationalFiniteSum.sum f (succ k) x) (succ k*A) B :=
  bound_congr (GaussianRationalFiniteSum.sum_succ f k x).eqSymm (succ_mul k A).eqSymm (.eqRefl _)
    (bounded_sum_same_den _ _ _ _ _ hB (.impE ih (le_trans (le_succ_self _) hk))
      (term_bound_at f N x A B k h hk))

theorem sum_bound (f : PTm 2) (N x A B : PTm n) (hB : Γ ⊢[PRAAx] le one B)
    (h : Γ ⊢[PRAAx] termsBounded f N x A B) :
    Γ ⊢[PRAAx] bounded (GaussianRationalFiniteSum.sum f N x) (N*A) B := by
  have all : Γ ⊢[PRAAx] .all (prefixBound f (Syn.shift N) (Syn.shift x) (Syn.shift A) (Syn.shift B) (var 0)) := by
    ipra_qfind (⟨le_QF _ _,le_QF _ _⟩) [subst_prefixBound]
    · exact .impI (bound_congr (GaussianRationalFiniteSum.sum_zero _ _).eqSymm (zero_mul A).eqSymm (.eqRefl _)
        (GaussianMonicResidualRadius.zero_bounded zero _ hB.wk))
    · exact .impI (prefix_step f _ _ _ _ _ (by simpa [Fm.shift,Syn.shift] using hB.shift.wk.wk)
        (by simpa only [Fm.shift,subst_termsBounded,Syn.shift] using h.shift.wk.wk) Prf.hyp0 Prf.hyp1)
  exact .impE (show Γ ⊢[PRAAx] prefixBound f N x A B N by
    simpa only [subst_prefixBound,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift] using all.allE N) (le_refl _)

/-- A nonzero original convolution entry has exactly the requested total degree. -/
theorem contribution_degree (K e i : PTm n)
    (he : Γ ⊢[PRAAx] le e (K+K)) (hi : Γ ⊢[PRAAx] le i K)
    (hd : Γ ⊢[PRAAx] le i (monus (K+K) e)) (hj : Γ ⊢[PRAAx] le (monus (monus (K+K) e) i) K) :
    Γ ⊢[PRAAx] monus K i+monus K (monus (monus (K+K) e) i) ≐ e := by
  ipra_lc natEq (eq_add_of_le he)-natEq (eq_add_of_le hi)+natEq (eq_add_of_le hd)-natEq (eq_add_of_le hj)

theorem large_degree {a b e H : PTm n} (h : Γ ⊢[PRAAx] a+b ≐ e) (he : Γ ⊢[PRAAx] le (H+H) e) :
    Γ ⊢[PRAAx] le H a ⋎ le H b := by
  refine .orE (lt_or_le a H) ?_ (.orI₁ Prf.hyp0)
  have h₁ := natEq (h.wk (ψ := lt a H))
  exact .orI₂ (by ipra_le sl he.wk+sl (Prf.hyp0 : (lt a H :: Γ) ⊢[PRAAx] lt a H)+1 using linear_combination h₁)

def smallCoefficients (q H B : PTm n) : Fm PTm n :=
  .all (le (Syn.shift H) (var 0) ⟶ bounded (coefficient (Syn.shift q) (var 0)) one (Syn.shift B))

theorem small_at (q H B j : PTm n) (h : Γ ⊢[PRAAx] smallCoefficients q H B)
    (hj : Γ ⊢[PRAAx] le H j) : Γ ⊢[PRAAx] bounded (coefficient q j) one B :=
  .impE (by simpa [smallCoefficients] using h.allE j) hj

def coarseCoefficients (q A : PTm n) : Fm PTm n :=
  .all (bounded (coefficient (Syn.shift q) (var 0)) (Syn.shift A) one)

ipra_subst smallCoefficients [Syn.shift_subst, Syn.subst_shift]

ipra_subst coarseCoefficients [Syn.shift_subst, Syn.subst_shift]

theorem coarse_at (q A j : PTm n) (h : Γ ⊢[PRAAx] coarseCoefficients q A) :
    Γ ⊢[PRAAx] bounded (coefficient q j) A one := by
  simpa [coarseCoefficients] using h.allE j

/-- In the original bounded convolution, a high total degree forces at least one small factor. -/
theorem high_contribution_bound (u v K e i H A B : PTm n)
    (he : Γ ⊢[PRAAx] le e (K+K)) (hH : Γ ⊢[PRAAx] le (H+H) e) (hi : Γ ⊢[PRAAx] le i K)
    (hB : Γ ⊢[PRAAx] le one B)
    (hu : Γ ⊢[PRAAx] coarseCoefficients u A) (hv : Γ ⊢[PRAAx] coarseCoefficients v A)
    (hsu : Γ ⊢[PRAAx] smallCoefficients u H B) (hsv : Γ ⊢[PRAAx] smallCoefficients v H B) :
    Γ ⊢[PRAAx] bounded
      (GaussianRationalPolynomialProduct.contribution (buffer u K) (buffer v K) K (monus (K+K) e) i) A B := by
  let k := monus (K+K) e; let j := monus k i
  refine .orE (lt_or_le k i)
    (bound_congr (GaussianRationalPolynomialProduct.contribution_outside _ _ _ _ _ Prf.hyp0).eqSymm
      (.eqRefl _) (.eqRefl _) (GaussianMonicResidualRadius.zero_bounded A B hB.wk)) ?_
  refine .orE (lt_or_le K j)
    (bound_congr ((GaussianRationalPolynomialProduct.contribution_inside (buffer u K) (buffer v K) K k i Prf.hyp1).eqTrans
      ((qmul_congr (.eqRefl _) (GaussianRationalLinearProduct.padded_outside (buffer v K) (succ K) j Prf.hyp0)).eqTrans
        (GaussianRationalSyntheticDivision.qmul_zero_right _))).eqSymm
      (.eqRefl _) (.eqRefl _) (GaussianMonicResidualRadius.zero_bounded A B hB.wk.wk)) ?_
  have hEntry : (le j K :: le i k :: Γ) ⊢[PRAAx]
      GaussianRationalPolynomialProduct.contribution (buffer u K) (buffer v K) K k i ≐
        qmul (coefficient u (monus K i)) (coefficient v (monus K j)) :=
    (GaussianRationalPolynomialProduct.contribution_inside _ _ K k i Prf.hyp1).eqTrans
      (qmul_congr (descending_at u K i hi.wk.wk)
        ((GaussianRationalLinearProduct.padded_inside _ _ _ ((succ_monus_succ _ _).eqTrans Prf.hyp0)).eqTrans
          (descending_at v K j Prf.hyp0)))
  refine .orE (large_degree (contribution_degree K e i he.wk.wk hi.wk.wk Prf.hyp1 Prf.hyp0) hH.wk.wk)
    (bound_congr hEntry.wk.eqSymm (one_mul _) (.eqRefl _)
      (GaussianRationalReciprocal.bounded_product_one_right hB.wk.wk.wk
        (small_at _ _ _ (monus K i) hsu.wk.wk.wk Prf.hyp0) (coarse_at _ _ (monus K j) hv.wk.wk.wk)))
    (bound_congr hEntry.wk.eqSymm (Common.mul_one_right _) (.eqRefl _)
      (GaussianRationalReciprocal.bounded_product_one_left hB.wk.wk.wk
        (coarse_at _ _ (monus K i) hu.wk.wk.wk) (small_at _ _ _ (monus K j) hsv.wk.wk.wk Prf.hyp0)))

theorem high_exponent_bound (u v K e H A B : PTm n)
    (he : Γ ⊢[PRAAx] le e (K+K)) (hH : Γ ⊢[PRAAx] le (H+H) e) (hB : Γ ⊢[PRAAx] le one B)
    (hu : Γ ⊢[PRAAx] coarseCoefficients u A) (hv : Γ ⊢[PRAAx] coarseCoefficients v A)
    (hsu : Γ ⊢[PRAAx] smallCoefficients u H B) (hsv : Γ ⊢[PRAAx] smallCoefficients v H B) :
    Γ ⊢[PRAAx] bounded (exponentCoefficient (product u v K) (K+K) e) (succ K*A) B := by
  let k := monus (K+K) e
  refine bound_congr ((exponent_inside (product u v K) (K+K) e he).eqTrans
    (GaussianRationalPolynomialProduct.product_lookup (buffer u K) (buffer v K) K K k
      (GaussianRationalMonicReconstruction.monus_le_left _ _))).eqSymm (.eqRefl _) (.eqRefl _)
    (sum_bound GaussianRationalPolynomialProduct.contributionBody (succ K)
      (GaussianRationalPolynomialProduct.data (buffer u K) (buffer v K) K k) A B hB ?_)
  ipra_enter [hin] with [leE := he, leH := hH, leB := hB, ca := hu, cb := hv, sa := hsu, sb := hsv]
  let s : PTm n → PTm (n+1) := Syn.shift; let Δ := lt (var 0) (succ (s K)) :: Γ.map Fm.shift
  simpa only [Δ,k,s,Syn.shift,GaussianRationalPolynomialProduct.subst_data,
    GaussianScalarExponentialProductLowDegrees.subst_buffer,PTm.subst_monus,PTm.subst_add,ConciseIPRA.PTm.subst_succ] using
    bound_congr (GaussianRationalPolynomialProduct.contribution_body_at (Γ := Δ) (buffer (s u) (s K)) (buffer (s v) (s K))
      (s K) (monus (s K+s K) (s e)) (var 0)).eqSymm (.eqRefl _) (.eqRefl _)
      (high_contribution_bound (s u) (s v) (s K) (s e) (var 0) (s H) (s A) (s B) leE leH
        ((succ_monus_succ _ _).eqSymm.eqTrans Prf.hyp0) leB ca cb sa sb)

theorem high_part_bound (u v K H A B : PTm n) (hH : Γ ⊢[PRAAx] le (H+H) (succ K))
    (hB : Γ ⊢[PRAAx] le one B) (hu : Γ ⊢[PRAAx] coarseCoefficients u A)
    (hv : Γ ⊢[PRAAx] coarseCoefficients v A) (hsu : Γ ⊢[PRAAx] smallCoefficients u H B)
    (hsv : Γ ⊢[PRAAx] smallCoefficients v H B) :
    Γ ⊢[PRAAx] bounded (highPart u v K) (K*(succ K*A)) B := by
  refine sum_bound (offB GaussianRationalPowerExpansion.termBody) K (pairT (succ K) (evaluationData u v K)) (succ K*A) B hB ?_
  ipra_enter [hi] with [hcut := hH, leB := hB, ca := hu, cb := hv, sa := hsu, sb := hsv]
  let s : PTm n → PTm (n+1) := Syn.shift; let i : PTm (n+1) := var 0
  have leE : (lt i (s K) :: Γ.map Fm.shift) ⊢[PRAAx] le (succ (s K)+i) (s K+s K) :=
    le_congr ((add_comm (succ i) (s K)).eqTrans ((add_succ (s K) i).eqTrans (succ_add (s K) i).eqSymm))
      (.eqRefl _) (add_le_add_right (s K) hi)
  simpa only [s,i,Syn.shift,subst_pairT,subst_evaluationData,PTm.subst_mul,ConciseIPRA.PTm.subst_succ] using
    bound_congr (high_part_term (s u) (s v) (s K) i hi).eqSymm (.eqRefl _) (.eqRefl _)
      (high_exponent_bound (s u) (s v) (s K) (succ (s K)+i) (s H) (s A) (s B) leE
        (le_trans hcut (le_add_right _ _)) leB ca cb sa sb)

/-- Past twice the disk radius, individual original factorial majorants decrease. -/
theorem term_order (R N i : PTm n) (hR : Γ ⊢[PRAAx] le (R+R) N) (hi : Γ ⊢[PRAAx] le N i) :
    Γ ⊢[PRAAx] le (pw R i*fact N) (pw R N*fact i) := by
  have e := eq_add_of_le hi
  exact le_congr (congrMul (congrAp2 powF e.eqSymm (.eqRefl _)) (.eqRefl _))
    (congrMul (.eqRefl _) (congrAp2 factF e.eqSymm (.eqRefl zero)))
    (RationalValueBounds.positive_cancel (le_succ_self one)
      (show Γ ⊢[PRAAx] le (two*(pw R (N+monus i N)*fact N)) (two*(pw R N*fact (N+monus i N))) by
        ipra_le sl (ExponentialTail.ratio_inv hR (monus i N))+𝔟 (ExponentialTail.tsum N R (monus i N))*𝔟 (fact N)))

def growthExponent (R : PTm n) : PTm n := R*(R+R)
def coarse (R : PTm n) : PTm n := pw two (growthExponent R)
def smallDen (p : PTm n) : PTm n := pw two (p+num 4)

theorem term_coarse_bound (R i : PTm n) (hR : Γ ⊢[PRAAx] le one R) :
    Γ ⊢[PRAAx] le (pw R i) (coarse R*fact i) := by
  have base : Γ ⊢[PRAAx] le (pw R (R+R)) (coarse R) := ExponentialTail.pow_bound R
  refine .orE (le_total i (R+R)) ?_ ?_
  · ipra_le sl (le_trans (GaussianFactorBudget.power_monotone_length R i (R+R) hR.wk Prf.hyp0) base.wk)+
      𝔟 (coarse R)*sl (GaussianRationalPolynomialExponential.factorial_positive i)
  · ipra_le sl (term_order (Γ := le (R+R) i :: Γ) R (R+R) i (le_refl _) Prf.hyp0)+
      𝔟 (pw R i)*sl (GaussianRationalPolynomialExponential.factorial_positive (R+R))+𝔟 (fact i)*sl base.wk

theorem term_dyadic_bound (R p i : PTm n) (hi : Γ ⊢[PRAAx] le (ExponentialTail.Nt R p) i) :
    Γ ⊢[PRAAx] le (smallDen p*pw R i) (fact i) := by
  let N := ExponentialTail.Nt R p; let D := smallDen p
  have term := term_order R N i (le_add_right _ _) hi
  have base := le_congr (congrMul (show Γ ⊢[PRAAx] D ≐ pw two (succ (succ (succ (succ p)))) from
    congrAp2 powF (by ipra_ring) (.eqRefl _)).eqSymm (.eqRefl (pw R N)))
    (.eqRefl (fact N)) (ExponentialTail.first_term (Γ := Γ) R p)
  exact RationalValueBounds.positive_cancel (GaussianRationalPolynomialExponential.factorial_positive N)
    (show Γ ⊢[PRAAx] le (fact N*(D*pw R i)) (fact N*fact i) by ipra_le 𝔟 D*sl term+𝔟 (fact i)*sl base)

ipra_subst growthExponent
ipra_subst coarse
ipra_subst smallDen

theorem coarse_coefficients (q R : PTm n) (hR : Γ ⊢[PRAAx] le one R) (hq : Γ ⊢[PRAAx] bounded q R one) :
    Γ ⊢[PRAAx] coarseCoefficients q (coarse R) := by
  ipra_enter with [hR' := hR, hq' := hq]
  let i : PTm (n+1) := var 0
  simpa only [i,Syn.shift,subst_coarse,coefficient] using
    GaussianCoefficientNameBounds.bounded_radius_mono _ _ _ _ _
      (GaussianRationalPolynomialExponential.factorial_positive i) (le_refl _)
      (le_congr (by ipra_ring) (.eqRefl _) (term_coarse_bound (Syn.shift R) i hR'))
      (GaussianRationalExponentialTail.term_bound (Syn.shift q) (Syn.shift R) i hq')

theorem small_coefficients (q R p : PTm n) (hq : Γ ⊢[PRAAx] bounded q R one) :
    Γ ⊢[PRAAx] smallCoefficients q (ExponentialTail.Nt R p) (smallDen p) := by
  ipra_enter [hi] with [hq' := hq]
  let s : PTm n → PTm (n+1) := Syn.shift; let i : PTm (n+1) := var 0
  simpa [s,i,Fm.shift,Syn.shift,coefficient,smallDen,ExponentialTail.Nt] using
    GaussianCoefficientNameBounds.bounded_radius_mono _ _ _ _ _
      (GaussianRationalPolynomialExponential.factorial_positive i)
      (GaussianFactorBudget.power_positive two _ (le_succ_self one))
      (le_congr (mul_comm (smallDen (s p)) (pw (s R) i)) (one_mul _).eqSymm (term_dyadic_bound (s R) (s p) i hi))
      (GaussianRationalExponentialTail.term_bound (s q) (s R) i hq')

def reserve (R p : PTm n) : PTm n := growthExponent R + (R+R) + p + num 40
def rectangleCutoff (R p : PTm n) : PTm n := num 16*reserve R p
def innerDemand (R p : PTm n) : PTm n := num 4*reserve R p

theorem degree_budget (R p : PTm n) : Γ ⊢[PRAAx]
    le (ExponentialTail.Nt R (innerDemand R p)+ExponentialTail.Nt R (innerDemand R p)) (succ (rectangleCutoff R p)) := by
  unfold rectangleCutoff innerDemand reserve growthExponent
  ipra_le 6*𝔟 (R*(R+R))+12*𝔟 R+8*𝔟 p+313

theorem count_budget (R p : PTm n) : Γ ⊢[PRAAx]
    le (rectangleCutoff R p*(succ (rectangleCutoff R p)*coarse R)*pw two p) (smallDen (innerDemand R p)) := by
  let J := reserve R p; let K := rectangleCutoff R p; let F := pw two (J+num 16); let G := growthExponent R
  have hK : Γ ⊢[PRAAx] le (succ K) F := le_trans
    (show Γ ⊢[PRAAx] le (succ (num 16*J)) (num 16*pw two J) by ipra_le 16*sl (Foundations.DyadicGain.amplitude_reserve J)+15)
    (le_congr (.eqRefl _) ((mul_comm _ _).eqTrans (pw_add two J (num 16)).eqSymm)
      (mul_le_mul_right (pw two J) (Foundations.DyadicGain.amplitude_absorb (num 16))))
  exact le_trans (le_congr (.eqRefl _)
    ((congrMul ((congrMul (.eqRefl F) (pw_add two (J+num 16) G).eqSymm).eqTrans
      (pw_add two (J+num 16) ((J+num 16)+G)).eqSymm) (.eqRefl _)).eqTrans
        (pw_add two ((J+num 16)+((J+num 16)+G)) p).eqSymm)
    (le_mul_mono (le_mul_mono (le_trans (le_succ_self K) hK) (le_mul_mono hK (le_refl (coarse R)))) (le_refl (pw two p))))
    (GaussianFactorBudget.power_monotone_length two _ _ (le_succ_self one)
      (by unfold innerDemand; change Γ ⊢[PRAAx] le ((J+num 16)+((J+num 16)+G)+p) (num 4*J+num 4)
          dsimp [J,G,reserve]; ipra_le 𝔟 (growthExponent R)+4*𝔟 R+𝔟 p+52))

/-- The actual high-degree part is at most the requested dyadic error. -/
theorem actual_high_part_dyadic (u v R p : PTm n) (hR : Γ ⊢[PRAAx] le one R)
    (hu : Γ ⊢[PRAAx] bounded u R one) (hv : Γ ⊢[PRAAx] bounded v R one) :
    Γ ⊢[PRAAx] bounded (highPart u v (rectangleCutoff R p)) one (pw two p) := by
  have b := GaussianFactorBudget.power_positive (Γ := Γ) two (innerDemand R p+num 4) (le_succ_self one)
  exact GaussianCoefficientNameBounds.bounded_radius_mono _ _ _ _ _ b
    (GaussianFactorBudget.power_positive two p (le_succ_self one))
    (le_congr (.eqRefl _) (one_mul _).eqSymm (count_budget R p))
    (high_part_bound u v (rectangleCutoff R p) (ExponentialTail.Nt R (innerDemand R p))
      (coarse R) (smallDen (innerDemand R p)) (degree_budget R p) b (coarse_coefficients u R hR hu)
      (coarse_coefficients v R hR hv) (small_coefficients u R _ hu) (small_coefficients v R _ hv))

theorem actual_scalar_product_dyadic (u v R p : PTm n) (hR : Γ ⊢[PRAAx] le one R)
    (hu : Γ ⊢[PRAAx] bounded u R one) (hv : Γ ⊢[PRAAx] bounded v R one) :
    Γ ⊢[PRAAx] distanceBounded
      (qmul (GaussianRationalPolynomialExponential.scalarSum u (rectangleCutoff R p))
        (GaussianRationalPolynomialExponential.scalarSum v (rectangleCutoff R p)))
      (GaussianRationalPolynomialExponential.scalarSum (GaussianRationalHorner.qadd u v) (rectangleCutoff R p))
      one (pw two p) :=
  bound_congr
    ((GaussianRationalSyntheticDivision.qsub_congr
      (GaussianScalarExponentialProductLowDegrees.exact_rectangular_product_split u v (rectangleCutoff R p))
      (.eqRefl _)).eqTrans (GaussianRationalSyntheticDivision.qadd_sub_cancel _ _
        (GaussianRationalFiniteSum.sum_canonical _ _ _))).eqSymm
    (.eqRefl _) (.eqRefl _) (actual_high_part_dyadic u v R p hR hu hv)

theorem actual_rectangular_degree_budget_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 2
    (le (ExponentialTail.Nt (var 0) (innerDemand (var 0) (var 1))+
      ExponentialTail.Nt (var 0) (innerDemand (var 0) (var 1))) (succ (rectangleCutoff (var 0) (var 1)))) :=
  closeUniv 2 (degree_budget _ _)

theorem actual_rectangular_count_budget_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 2
    (le (rectangleCutoff (var 0) (var 1)*(succ (rectangleCutoff (var 0) (var 1))*coarse (var 0))*pw two (var 1))
      (smallDen (innerDemand (var 0) (var 1)))) :=
  closeUniv 2 (count_budget _ _)

theorem original_rectangular_exponential_tail_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 4
    (le one (var 2) ⟶ bounded (var 0) (var 2) one ⟶ bounded (var 1) (var 2) one ⟶
      distanceBounded
        (qmul (GaussianRationalPolynomialExponential.scalarSum (var 0) (rectangleCutoff (var 2) (var 3)))
          (GaussianRationalPolynomialExponential.scalarSum (var 1) (rectangleCutoff (var 2) (var 3))))
        (GaussianRationalPolynomialExponential.scalarSum (GaussianRationalHorner.qadd (var 0) (var 1))
          (rectangleCutoff (var 2) (var 3))) one (pw two (var 3))) :=
  closeUniv 4 (.impI (.impI (.impI (actual_scalar_product_dyadic _ _ _ _ hyp2 Prf.hyp1 Prf.hyp0))))

end LeanProofs.IPRA.Analysis.GaussianScalarExponentialProductTail
