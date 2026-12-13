import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLinearDegreeWitness

/-! A positive prefix of a power has room for its linear factor. At
power zero only the constant term occurs, even for radix one. -/

set_option autoImplicit false
set_option maxHeartbeats 1560000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalLowCoefficientConvolution
  (exponentCoefficient subst_exponentCoefficient exponent_outside)
open GaussianRationalHorner (qzero subst_qzero)
open GaussianRationalMonicReduction (subst_singleton)
open GaussianRationalSyntheticDivision (qone subst_qone)
open GaussianRationalPolynomialPowers (powerPrefix)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open TerminalFillingKronecker (totalDegree substitutedExponent)
open TerminalFillingTraceLabelCounts (degreeCounts subst_degreeCounts)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem degree_support_unit (T U : PTm n) :
    Γ ⊢[PRAAx] degreeSupport (GaussianRationalMonicReduction.singleton qone) zero T U zero := by
  unfold degreeSupport
  ipra_enter [he,_live] using [subst_exponentCoefficient,subst_qzero,subst_singleton,
    subst_qone,subst_degreeWord]
  ipra_rw [le_antisymm (Common.le_of_lt_succ he) (zero_le _)] using [subst_degreeWord]
  exact degree_word_zero _ _

theorem degree_power_zero (P H K T U : PTm n) :
    Γ ⊢[PRAAx] degreeSupport (powerPrefix P H K zero) (zero*H) T U zero := by
  ipra_rw [GaussianRationalPolynomialPowers.prefix_zero P H K,zero_mul H]
    using [subst_degreeSupport]
  exact degree_support_unit _ _

theorem degree_power_next (P H K T U i : PTm n)
    (h : Γ ⊢[PRAAx] degreeSupport P H T U one)
    (room : Γ ⊢[PRAAx] le (succ i) T) (hi : Γ ⊢[PRAAx] lt i K)
    (prev : Γ ⊢[PRAAx] degreeSupport (powerPrefix P H K i) (i*H) T U i) :
    Γ ⊢[PRAAx] degreeSupport (powerPrefix P H K (succ i)) (succ i*H) T U (succ i) := by
  have width : Γ ⊢[PRAAx] succ i*H ≐ i*H+H := by ipra_ring
  have step : Γ ⊢[PRAAx] succ i ≐ i+one := by ipra_ring
  ipra_rw [GaussianRationalPolynomialPowers.prefix_succ P H K i hi,width,step]
    using [subst_degreeSupport]
  exact degree_support_product _ _ _ _ _ _ _ _ prev h (le_congr step (.eqRefl _) room)

/-- A form of `degreeSupport` without local let-bindings, for bounded induction. -/
def boundedDegree (P J T U k : PTm n) :=
  Fm.all (lt (var 0) (succ (Syn.shift J)) ⟶
    neg (exponentCoefficient (Syn.shift P) (Syn.shift J) (var 0) ≐ qzero) ⟶
    substitutedExponent (degreeCounts (succ (Syn.shift T)) (var 0) (Syn.shift U))
      (succ (Syn.shift T)) (Syn.shift U) ≐ var 0 ⋏
    totalDegree (degreeCounts (succ (Syn.shift T)) (var 0) (Syn.shift U)) (Syn.shift U) ≐
      Syn.shift k)
ipra_subst boundedDegree [Syn.shift_subst,Syn.subst_shift,subst_exponentCoefficient,subst_qzero,
  substitutedExponent,totalDegree,subst_degreeCounts]

theorem linear_power_prefix_support (P H T U K j : PTm n)
    (h : Γ ⊢[PRAAx] le one T ⟶ degreeSupport P H T U one) (room : Γ ⊢[PRAAx] le K T)
    (hj : Γ ⊢[PRAAx] le j K) :
    Γ ⊢[PRAAx] degreeSupport (powerPrefix P H K j) (j*H) T U j := by
  change Γ ⊢[PRAAx] boundedDegree (powerPrefix P H K j) (j*H) T U j
  ipra_binduct_upto j using [subst_boundedDegree,GaussianRationalPolynomialPowers.subst_prefix]
  · exact degree_power_zero P H K T U
  · ipra_step [ih,hi] with [h,room,hj] using [subst_boundedDegree,
      GaussianRationalPolynomialPowers.subst_prefix,subst_degreeSupport]
    have step := le_trans hi hj
    have bound := le_trans step room
    ipra_scope z sh Δ
    exact degree_power_next (sh P) (sh H) (sh K) (sh T) (sh U) z
      (h.impE (le_trans (Common.one_le_succ _) bound)) bound step ih

theorem linear_power_support (M m A i T U : PTm n)
    (h : Γ ⊢[PRAAx] rowInRange M m i U) (room : Γ ⊢[PRAAx] le (entry A i) T) :
    let H := pw (succ T) U
    Γ ⊢[PRAAx] degreeSupport (linearPower M m (succ T) H A i) (entry A i * H) T U (entry A i) :=
  linear_power_prefix_support _ _ _ _ _ _
    (.impI (linear_polynomial_support _ _ _ _ _ Prf.hyp0 h.wk)) room (le_refl _)

#print axioms degree_support_unit
#print axioms degree_power_zero
#print axioms degree_power_next
#print axioms linear_power_prefix_support
#print axioms linear_power_support

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst
