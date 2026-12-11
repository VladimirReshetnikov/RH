import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistReciprocalSampleBudget
import IPRADerivations.Analysis.Gamma.Zeta.Dirichlet.Tails.GaussianGammaZetaDirichletFiniteRate
import IPRADerivations.Core.InductTactics

/-! The reciprocal series on its original finite row clock has a
linear budget in the inverse gap. The clipping ensures that the
precision surcharge is counted once per retained row. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistReciprocalSeriesBudget

open_ipra
open LeanProofs.IPRA.Analysis
open TwistReciprocalSampleBudget (shell_sample_budget)
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono)
open GaussianEulerPositiveScalingConstant (inverseF inverseData)
open GaussianGammaEulerHeadShift (shifted)
open GaussianGammaZetaDirichletRowDecay (block row_decay)
open GaussianGammaZetaDirichletBlock (value subst_prefix)
open GaussianGammaZetaDirichletTail (clip clip_eq_left clip_eq_right prefix_index_congr)
open GaussianGammaZetaMellinDampedImproper (dirichletF dirichletBody parameters dirichlet_at)
open GaussianGammaZetaDirichletFiniteRate (prefixData)
open GaussianNamedFiniteSumFamily (body term_at)
open GaussianRationalDistanceOrder
  (distance_congr distance_radius_mono_same norm_from_distance_same)
open GaussianRationalHorner (positive_product)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalReciprocal (bound_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "Source" => GaussianEulerIntegralGammaIdentification.source
local notation "𝔞" t:max => Groth.ι (IPRA.Q.mk Γ t)

private theorem clipped_shell (p M z R B A h : PTm n) (hz : Γ ⊢[PRAAx] Source z R B A) :
    let J := clip M (block A h)
    let K := clip M (block A (succ h))
    Γ ⊢[PRAAx] le J K ⋏ distanceBounded (value p K z R B A) (value p J z R B A)
      (A*unit p+num 3*monus K J*unit h) (unit h*unit p) := by
  intro J K
  let L := block A h
  let H := block A (succ h)
  have growth : Γ ⊢[PRAAx] le L H :=
    pw_le_pw A (GaussianExponentialReference.unit_monotone (le_succ_self h))
  have scale := positive_product _ _ (unit_positive (Γ := Γ) h) (unit_positive p)
  ipra_cases (le_total M L) as [before, after] with [hz, growth, scale]
  · have left := clip_eq_left M L before
    have right := clip_eq_left M H (le_trans before growth)
    refine .andI (le_congr left.eqSymm right.eqSymm (le_refl M)) ?_
    have near := GaussianRationalPowerDifference.distance_refl_zero (value p M z R B A) _ scale
    exact distance_radius_mono_same scale (zero_le _)
      (distance_congr (prefix_index_congr p _ _ z R B A right).eqSymm
        (prefix_index_congr p _ _ z R B A left).eqSymm (.eqRefl _) (.eqRefl _) near)
  · let Δ := le L M :: Γ
    have left := clip_eq_right M L after
    have middle : Δ ⊢[PRAAx] le L K := by
      ipra_cases (le_total M H) as [beforeEnd, afterEnd] with [after, growth]
      · exact le_congr (.eqRefl _) (clip_eq_left M H beforeEnd).eqSymm after
      · exact le_congr (.eqRefl _) (clip_eq_right M H afterEnd).eqSymm growth
    have forward := (eq_add_of_le middle).eqSymm
    have upper := Probability.FiniteLaws.min_le_right (Γ := Δ) M H
    have near := shell_sample_budget p (monus K L) z R B A h hz
      (le_congr forward.eqSymm (.eqRefl _) upper)
    exact .andI (le_congr left.eqSymm (.eqRefl _) middle)
      (distance_congr (prefix_index_congr p _ _ z R B A forward)
        (prefix_index_congr p _ _ z R B A left).eqSymm
        (congrMul (congrMul (.eqRefl _) (congrMonus (.eqRefl K) left.eqSymm)) (.eqRefl _)
          |> congrAdd (.eqRefl _)) (.eqRefl _) near)

private def cost (p A N h : PTm n) : PTm n :=
  (unit h+two*A*pred (unit h))*unit p+num 3*N*unit h

ipra_subst cost [two]

private def prefixBound (p M z R B A h : PTm n) : Fm PTm n :=
  bounded (value p (clip M (block A h)) z R B A) (cost p A (clip M (block A h)) h) (unit h*unit p)

ipra_subst prefixBound [subst_prefix]

private theorem block_zero (A : PTm n) : Γ ⊢[PRAAx] block A zero ≐ one :=
  (congrAp2 powF (.eqRefl A) (pw_zero two)).eqTrans (GaussianPolynomialPerturbation.one_power A)

private theorem prefix_at_one (p z R B A : PTm n) :
    Γ ⊢[PRAAx] value p one z R B A ≐ ap2 inverseF p (inverseData (shifted z B) B one one) := by
  let t := body inverseF dirichletBody
  let x := parameters (shifted z B) (R+one) B A
  have read := (term_at (Γ := Γ) inverseF dirichletBody zero p x).eqTrans
    (congrAp2 inverseF (.eqRefl _) (dirichlet_at zero (shifted z B) (R+one) B A))
  exact GaussianRationalFiniteSum.sum_singleton t (pairT p x) read
    (GaussianRadiusExponentialName.sample_canonical _ _ _ _)

private theorem prefix_base (p M z R B A : PTm n) (hz : Γ ⊢[PRAAx] Source z R B A)
    (hM : Γ ⊢[PRAAx] le one M) : Γ ⊢[PRAAx] prefixBound p M z R B A zero := by
  let J := clip M (block A zero)
  have start := block_zero (Γ := Γ) A
  have eq : Γ ⊢[PRAAx] J ≐ one := (clip_eq_right M (block A zero)
    (le_congr start.eqSymm (.eqRefl _) hM)).eqTrans start
  have row := row_decay p z R B A zero one hz
    (le_congr start.eqSymm (.eqRefl _) (le_refl one))
  have H : Γ ⊢[PRAAx] unit zero ≐ one := pw_zero two
  have P : Γ ⊢[PRAAx] pred (unit zero) ≐ zero :=
    (congrPred H).eqTrans (pred_succ zero)
  unfold prefixBound
  exact bound_congr ((prefix_index_congr p _ _ z R B A eq).eqTrans (prefix_at_one p z R B A)).eqSymm
    (by unfold cost; ipra_lc -𝔞 (unit p)*natEq H - 2*𝔞 A*𝔞 (unit p)*natEq P - 3*𝔞 (unit zero)*natEq eq)
    (by ipra_ring) row

private theorem unit_as_succ (h : PTm n) : Γ ⊢[PRAAx] unit h ≐ pred (unit h)+one :=
  (Common.pos_of_one_le (unit_positive h)).eqTrans (succ_eq_add_one _)

private theorem prefix_step (p M z R B A h : PTm n)
    (hz : Γ ⊢[PRAAx] Source z R B A)
    (ih : Γ ⊢[PRAAx] prefixBound p M z R B A h) :
    Γ ⊢[PRAAx] prefixBound p M z R B A (succ h) := by
  let J := clip M (block A h)
  let K := clip M (block A (succ h))
  let H := unit h
  let V := unit (succ h)
  let P := unit p
  have hP := unit_positive (Γ := Γ) p
  have hH := unit_positive (Γ := Γ) h
  have hV := unit_positive (Γ := Γ) (succ h)
  have shell := clipped_shell p M z R B A h hz
  have total := (eq_add_of_le shell.andE₁).eqSymm
  have near := norm_from_distance_same (positive_product _ _ hH hP) shell.andE₂ ih
  have twice : Γ ⊢[PRAAx] V ≐ H*two := pw_succ two h
  have predTwice : Γ ⊢[PRAAx] pred V ≐ two*pred H+one := by
    ipra_lc natEq twice - natEq (unit_as_succ (Γ := Γ) (succ h)) + 2*natEq (unit_as_succ (Γ := Γ) h)
  unfold prefixBound
  refine bounded_radius_mono _ _ _ _ _ (positive_product _ _ hH hP) (positive_product _ _ hV hP) ?_ near
  change Γ ⊢[PRAAx] le
    ((A*P+num 3*monus K J*H + ((H+two*A*pred H)*P+num 3*J*H))*(V*P))
    (((V+two*A*pred V)*P+num 3*K*V)*(H*P))
  have previous := natEq (show Γ ⊢[PRAAx] J+monus K J ≐ K from total)
  ipra_le 0 using
    rw [natEq predTwice, natEq twice]
    ipra_simps
    linear_combination -6*𝔞 H*𝔞 H*𝔞 P*previous

private theorem accumulated (p M z R B A h : PTm n)
    (hz : Γ ⊢[PRAAx] Source z R B A) (hM : Γ ⊢[PRAAx] le one M) :
    Γ ⊢[PRAAx] prefixBound p M z R B A h := by
  ipra_induct h (le_QF _ _) using [subst_prefixBound]
  · exact prefix_base p M z R B A hz hM
  · ipra_step [ih] with [hz] using [GaussianEulerIntegralGammaIdentification.subst_source]
    exact prefix_step _ _ _ _ _ _ _ hz ih

/-- Every finite prefix on the original Dirichlet row clock has
norm at most `1+2A+3M/2^p`. -/
theorem reciprocal_prefix_budget (p M z R B A : PTm n)
    (hz : Γ ⊢[PRAAx] Source z R B A) (hM : Γ ⊢[PRAAx] le one M) :
    Γ ⊢[PRAAx] bounded (value p M z R B A) ((one+two*A)*unit p+num 3*M) (unit p) := by
  let U := unit M
  let P := unit p
  have hU := unit_positive (Γ := Γ) M
  have hP := unit_positive (Γ := Γ) p
  have hA := hz.andE₁.andE₁
  have large : Γ ⊢[PRAAx] le M (block A M) := by
    exact le_trans (le_trans (le_succ_self M) (RationalClosure.succ_le_two_pow M))
      (le_congr (pw_one U) (.eqRefl _) (pw_le_pw_exp hU hA))
  have endAt := clip_eq_left M (block A M) large
  have whole := accumulated p M z R B A M hz hM
  have paid : Γ ⊢[PRAAx] bounded (value p M z R B A) (cost p A M M) (U*P) :=
    bound_congr (prefix_index_congr p _ _ z R B A endAt)
      (congrAdd (.eqRefl _) (congrMul (congrMul (.eqRefl _) endAt) (.eqRefl _))) (.eqRefl _) whole
  refine bounded_radius_mono _ _ _ _ _ (positive_product _ _ hU hP) hP ?_ paid
  have predLe : Γ ⊢[PRAAx] le (pred U) U := le_of_eq_add (d := one) (unit_as_succ M)
  unfold cost
  ipra_le 2*𝔞 A*𝔞 P*𝔞 P*sl predLe

/-- The named prefix also has a linear bound on its public clock.
Its automatic row clock absorbs the number of retained terms. -/
theorem named_reciprocal_prefix_budget (p M z R B A : PTm n)
    (hz : Γ ⊢[PRAAx] Source z R B A) (hM : Γ ⊢[PRAAx] le one M) :
    Γ ⊢[PRAAx] bounded (ap2 dirichletF p (prefixData M z R B A))
      ((one+two*A)*unit p+num 3) (unit p) := by
  let k := GaussianFastValueCut.exponent M p
  let x := parameters (shifted z B) (R+one) B A
  have rows := reciprocal_prefix_budget k M z R B A hz hM
  have count := GaussianFastValueCut.query_budget (Γ := Γ) M p
  have read := GaussianNamedFiniteSumFamily.sample_at (Γ := Γ) inverseF dirichletBody p M x
  refine bound_congr read.eqSymm (.eqRefl _) (.eqRefl _) ?_
  refine bounded_radius_mono _ _ _ _ _ (unit_positive k) (unit_positive p) ?_ rows
  ipra_le 3*sl count

#print axioms reciprocal_prefix_budget
#print axioms named_reciprocal_prefix_budget

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistReciprocalSeriesBudget
