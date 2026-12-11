import IPRADerivations.AnalyticNumberTheory.GRH.Completion.LastCentreModel

/-!
# The reference model without partial fractions at `s = 0`

## The reference formula

`New/Reduction/Zeros/PrimeError.lean`, lines 353–357: the transform is
`Φ(s) = (G_q(s)/s − G_q(1))/(s − 1)`; `Lib/Analytic/Landau.lean`, line 229: `Ψ(s) = K/(s − β) − Φ(s)`.
`PoleSumAlgebra.regular_eq_reference` writes `Ψ` as a sum of simple poles; its weights
`±(1/f)/((r0 − p)(r1 − p))` and the residue `G(0)` at `s = 0` need every root `p` away from the chart
point `r0` of `s = 0`. Here `Ψ` is written without them.

## The algebra

Notation of `PoleSumAlgebra`: the chart coordinate is `z = s + r0`, `r1 = chartOne r0`, `g = 1/f`,
`S_R(z) = rootSum R N z`, `G(z) = logMean f S_u(z) S_t(z) = ((S_t(z) − S_u(z)) − 1)·g`,
`chartModel K rb κ f r0 Ru Rt z = K/(z − rb) − (G(z)/(z − r0) − κ)/(z − r1)`.

With `κ = G(r1)`:

  `(G(z)/s − κ)/(s − 1) = (1/s)·((G(z) − κ)/(s − 1) − κ)`     (`s = z − r0`, `s ≠ 0, 1`),
  `(1/(z − p) − 1/(r1 − p))/(s − 1) = −(1/(r1 − p))·(1/(z − p))`,

so

  `Ψ(z) = K/(z − rb) + κ/(z − r0) + (1/(z − r0))·(Σ_t W_i/(z − Rt_i) + Σ_u W_i/(z − Ru_i))`,

with the weights `reducedWeight g r0 p = g·(1/(r1 − p))` of the twisted roots and
`reducedWeight (−g) r0 p` of the untwisted roots: in the plane coordinate `p_s = p − r0` these are
`±1/(f·(1 − p_s))`. The residue of the right side at a twisted root `p` is
`g/((p − r0)(r1 − p)) = PoleSumAlgebra.poleWeight (−g) r0 p`: the same function, with the factor
`1/(z − r0)` not expanded in partial fractions.

* `reduced_term`: `reducedWeight a r0 p·(1/(z − p)) = a·(1/(z − r1))·(1/(r1 − p) − 1/(z − p))` for
  `z ≠ p, r1`, `p ≠ r1` (`reducedTerm`);
* `reduced_sum_closed`: if every summand is in this form (`reducedLaw`), then by induction
  `poleSum R W N z = a·(1/(z − r1))·(S_R(r1) − S_R(z))` (`reducedForm`);
* `reducedFrom W R a r0 N`: `W_i ≐ reducedWeight a r0 R_i` for `i < N`; `reduced_law`: `reducedLaw`
  from the weights and the separations of the list from `z` and from `r1` and of `z` from `r1`;
* `zeroFreeModel K rb κ r0 Ru Wu Rt Wt z`: the right side above;
* `zero_free_eq_reference`: **if `κ ≐ G(r1)`, then `chartModel K rb κ f r0 Ru Rt z ≐
  zeroFreeModel K rb κ r0 Ru Wu Rt Wt z`**;
* `zero_free_split`: `zeroFreeModel K rb κ r0 Ru Wu Rt Wt z ≐ C(z − r0) − c(z − r0)·(Σ_u(z) − Σ_t(z))`
  with `C = ReferenceModelAlgebra.regular K (rb − r0) κ f`, `c = ReferenceModelAlgebra.factor f`:
  the same regular part and the same factor as `LastCentreModel.polar_model_split`.

Not proved here: the hypotheses of `zero_free_eq_reference` are `1 ≤ e, F, e₀, F₀`, the equation
`κ ≐ logMean f S_u(r1) S_t(r1)` (`hκ`, as in `PoleSumAlgebra.regular_eq_reference`), the weights
(`hWu`, `hWt`), the separations `e/F` of every entry of `Ru` and `Rt` from `z` and from `r1`, of `z`
from `r1`, and the separation `e₀/F₀` of `z` from `r0`. Against `regular_eq_reference` the
separations `farU0`, `farT0` of the roots from `r0` are absent, and no value at `r0` occurs.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.ZeroFreeModelAlgebra

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalHorner (qadd qmul qzero)
open GaussianRationalMetric (qsub qnegative)
open GaussianRationalReciprocal (reciprocal qone)
open GaussianRationalSyntheticDivision (qadd_congr qsub_congr qmul_congr)
open GaussianRationalLowerBounds (lower reciprocal_identity_of_lower)
open GaussianRationalRootLogDerivative (rootBody rootSum term_at)
open WeightedContourTables (chartOne)
open WeightedContourNode (chartModel)
open ReferenceModelAlgebra (logMean regular factor)
open TubeMarksNodes (factorsApart factor_at)
open ModelGermPole (reciprocal_congr)
open PoleSumAlgebra (partial_fraction poleSum pole_sum_zero pole_sum_succ)
open LastCentreModel (chart_model_split)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### One pole -/

/-- `a·(1/(r1 − p))`, `r1 = chartOne r0`: in the plane coordinate `p_s = p − r0` this is
`a/(1 − p_s)`. -/
def reducedWeight (a r0 p : PTm n) : PTm n := qmul a (reciprocal (qsub (chartOne r0) p))

/-- `a·(v·(S1 − S))`. -/
def reducedCombo (a v S S1 : PTm n) : PTm n := qmul a (qmul v (qsub S1 S))

/-- `a·(1/(z − r1))·(S1 − S)`. -/
def reducedForm (a r0 z S S1 : PTm n) : PTm n :=
  reducedCombo a (reciprocal (qsub z (chartOne r0))) S S1

/-- The closed form of one pole `p`: `S = 1/(z − p)`, `S1 = 1/(r1 − p)`. -/
def reducedTerm (a r0 z p : PTm n) : PTm n :=
  reducedForm a r0 z (reciprocal (qsub z p)) (reciprocal (qsub (chartOne r0) p))

ipra_subst reducedWeight
ipra_subst reducedCombo
ipra_subst reducedForm
ipra_subst reducedTerm

/-- **One reduced pole in closed form.** For `z ≠ p, r1` and `p ≠ r1`:
`reducedWeight a r0 p·(1/(z − p)) = a·(1/(z − r1))·(1/(r1 − p) − 1/(z − p))`. -/
theorem reduced_term (a z p r0 : PTm n)
    (hT : Γ ⊢[PRAAx] qmul (qsub z p) (reciprocal (qsub z p)) ≐ qone)
    (hT1 : Γ ⊢[PRAAx] qmul (qsub (chartOne r0) p) (reciprocal (qsub (chartOne r0) p)) ≐ qone)
    (hv : Γ ⊢[PRAAx] qmul (qsub z (chartOne r0)) (reciprocal (qsub z (chartOne r0))) ≐ qone) :
    Γ ⊢[PRAAx] qmul (reducedWeight a r0 p) (reciprocal (qsub z p)) ≐ reducedTerm a r0 z p :=
  let f := partial_fraction (qsub (chartOne r0) p) (qsub z p) (reciprocal (qsub (chartOne r0) p))
    (reciprocal (qsub z p)) (reciprocal (qsub z (chartOne r0))) hT1 hT
    ((qmul_congr (by ipra_gauss_eq) (.eqRefl _)).eqTrans hv)
  (by ipra_gauss_eq using [reducedWeight] : Γ ⊢[PRAAx]
      qmul (reducedWeight a r0 p) (reciprocal (qsub z p)) ≐
      qmul a (qmul (reciprocal (qsub (chartOne r0) p)) (reciprocal (qsub z p)))).eqTrans
    ((qmul_congr (.eqRefl a) f).eqTrans
      (by ipra_gauss_eq using [reducedTerm, reducedForm, reducedCombo]))

/-! ### The pole sum of a root list with the reduced weights -/

private theorem root_sum_succ (R k z : PTm n) :
    Γ ⊢[PRAAx] rootSum R (succ k) z ≐ qadd (rootSum R k z) (reciprocal (qsub z (entry R k))) :=
  (GaussianRationalFiniteSum.sum_succ rootBody k (pairT R z)).eqTrans
    (qadd_congr (.eqRefl _) (term_at R z k))

theorem reduced_form_congr {a r0 z S S' S1 S1' : PTm n} (h : Γ ⊢[PRAAx] S ≐ S')
    (h1 : Γ ⊢[PRAAx] S1 ≐ S1') :
    Γ ⊢[PRAAx] reducedForm a r0 z S S1 ≐ reducedForm a r0 z S' S1' := by
  ipra_congr (reducedForm (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
    with [.eqRefl a, .eqRefl r0, .eqRefl z, h, h1]

/-- Every summand `i < N` of the pole sum is in the reduced closed form. -/
def reducedLaw (R W a r0 z N : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift N) ⟶
    qmul (entry (Syn.shift W) (var 0)) (reciprocal (qsub (Syn.shift z) (entry (Syn.shift R) (var 0)))) ≐
      reducedTerm (Syn.shift a) (Syn.shift r0) (Syn.shift z) (entry (Syn.shift R) (var 0)))

ipra_subst reducedLaw [Syn.shift_subst, Syn.subst_shift]

theorem reduced_law_at (R W a r0 z N i : PTm n) (h : Γ ⊢[PRAAx] reducedLaw R W a r0 z N)
    (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] qmul (entry W i) (reciprocal (qsub z (entry R i))) ≐ reducedTerm a r0 z (entry R i) := by
  ipra_elim h at i with [hi] using [reducedLaw]

/-- The statement of the induction: the pole sum of the first `k ≤ N` entries in closed form. -/
def reducedSumLaw (R W a r0 z N k : PTm n) : Fm PTm n :=
  le k N ⟶ poleSum R W k z ≐ reducedForm a r0 z (rootSum R k z) (rootSum R k (chartOne r0))

ipra_subst reducedSumLaw

theorem reduced_sum_zero (R W a r0 z : PTm n) :
    Γ ⊢[PRAAx] poleSum R W zero z ≐
      reducedForm a r0 z (rootSum R zero z) (rootSum R zero (chartOne r0)) := by
  refine (pole_sum_zero R W z).eqTrans (.eqTrans ?_
    (reduced_form_congr (GaussianRationalFiniteSum.sum_zero rootBody (pairT R z)).eqSymm
      (GaussianRationalFiniteSum.sum_zero rootBody (pairT R (chartOne r0))).eqSymm))
  ipra_gauss_eq using [reducedForm, reducedCombo]

theorem reduced_sum_step (R W a r0 z N k : PTm n) (terms : Γ ⊢[PRAAx] reducedLaw R W a r0 z N)
    (hk : Γ ⊢[PRAAx] lt k N) (ih : Γ ⊢[PRAAx] reducedSumLaw R W a r0 z N k) :
    Γ ⊢[PRAAx] poleSum R W (succ k) z ≐
      reducedForm a r0 z (rootSum R (succ k) z) (rootSum R (succ k) (chartOne r0)) := by
  refine (pole_sum_succ R W k z).eqTrans (.eqTrans
    (qadd_congr (Prf.impE ih (le_trans (le_succ_self k) hk)) (reduced_law_at R W a r0 z N k terms hk))
    (.eqTrans ?_ (reduced_form_congr (root_sum_succ R k z).eqSymm
      (root_sum_succ R k (chartOne r0)).eqSymm)))
  ipra_gauss_eq using [reducedTerm, reducedForm, reducedCombo]

/-- **The pole sum of a root list with the reduced weights, in closed form**:
`Σ_{i<N} W_i/(z − R_i) = a·(1/(z − r1))·(S(r1) − S(z))`, `S = rootSum R N`. -/
theorem reduced_sum_closed (R W a r0 z N : PTm n) (terms : Γ ⊢[PRAAx] reducedLaw R W a r0 z N) :
    Γ ⊢[PRAAx] poleSum R W N z ≐ reducedForm a r0 z (rootSum R N z) (rootSum R N (chartOne r0)) := by
  have all : Γ ⊢[PRAAx] .all (reducedSumLaw (Syn.shift R) (Syn.shift W) (Syn.shift a) (Syn.shift r0)
      (Syn.shift z) (Syn.shift N) (var 0)) := by
    ipra_qfind (⟨le_QF _ _, trivial⟩) [subst_reducedSumLaw]
    · exact .impI (reduced_sum_zero R W a r0 z).wk
    · exact .impI (reduced_sum_step _ _ _ _ _ _ _
        (by simpa only [Fm.shift, subst_reducedLaw, Syn.shift] using terms.shift.wk.wk)
        Prf.hyp0 Prf.hyp1)
  exact .impE (show Γ ⊢[PRAAx] reducedSumLaw R W a r0 z N N by
    simpa only [subst_reducedSumLaw, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using all.allE N)
    (le_refl _)

/-! ### The reduced weights of a root list -/

/-- `W_i ≐ reducedWeight a r0 R_i` for every `i < N`. -/
def reducedFrom (W R a r0 N : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift N) ⟶
    entry (Syn.shift W) (var 0) ≐ reducedWeight (Syn.shift a) (Syn.shift r0) (entry (Syn.shift R) (var 0)))

ipra_subst reducedFrom [Syn.shift_subst, Syn.subst_shift]

theorem reduced_at (W R a r0 N i : PTm n) (h : Γ ⊢[PRAAx] reducedFrom W R a r0 N)
    (hi : Γ ⊢[PRAAx] lt i N) : Γ ⊢[PRAAx] entry W i ≐ reducedWeight a r0 (entry R i) := by
  ipra_elim h at i with [hi] using [reducedFrom]

/-- **The summands in the reduced closed form**, from the weights and the separations of the list
from `z` and from `r1`. No separation from `r0` enters. -/
theorem reduced_law (R W a r0 z N e F : PTm n) (he : Γ ⊢[PRAAx] le one e) (hF : Γ ⊢[PRAAx] le one F)
    (hN : Γ ⊢[PRAAx] le N (length R)) (hW : Γ ⊢[PRAAx] reducedFrom W R a r0 N)
    (farZ : Γ ⊢[PRAAx] factorsApart R z e F)
    (far1 : Γ ⊢[PRAAx] factorsApart R (chartOne r0) e F)
    (hv : Γ ⊢[PRAAx] qmul (qsub z (chartOne r0)) (reciprocal (qsub z (chartOne r0))) ≐ qone) :
    Γ ⊢[PRAAx] reducedLaw R W a r0 z N := by
  unfold reducedLaw
  ipra_enter [hi] with [he, hF, hN, hW, farZ, far1, hv]
  have hl := le_trans hi hN
  exact (qmul_congr (reduced_at _ _ _ _ _ (var 0) hW hi) (.eqRefl _)).eqTrans
    (reduced_term _ _ _ _
      (reciprocal_identity_of_lower _ _ _ he hF (factor_at _ _ _ _ (var 0) farZ hl))
      (reciprocal_identity_of_lower _ _ _ he hF (factor_at _ _ _ _ (var 0) far1 hl)) hv)

/-! ### The reference model -/

/-- The model without partial fractions at `s = 0`:
`K/(z − rb) + κ/(z − r0) + (1/(z − r0))·(Σ_t W_i/(z − Rt_i) + Σ_u W_i/(z − Ru_i))`. -/
def zeroFreeModel (K rb κ r0 Ru Wu Rt Wt z : PTm n) : PTm n :=
  qadd (qadd (qmul K (reciprocal (qsub z rb))) (qmul κ (reciprocal (qsub z r0))))
    (qmul (reciprocal (qsub z r0))
      (qadd (poleSum Rt Wt (length Rt) z) (poleSum Ru Wu (length Ru) z)))

ipra_subst zeroFreeModel

/-- The reference formula against the reduced closed forms of the two pole sums, for `s ≠ 0, 1`
(`u = 1/s`, `v = 1/(s − 1)`): `P − (G·u − G₁)·v = P + G₁·u + u·(g·v·(St1 − St) − g·v·(Su1 − Su))`. -/
private theorem core (P g u v s Su St Su1 St1 : PTm n)
    (hs : Γ ⊢[PRAAx] qmul s u ≐ qone) (h1 : Γ ⊢[PRAAx] qmul (qsub s qone) v ≐ qone) :
    Γ ⊢[PRAAx]
      qsub P (qmul (qsub (qmul (qmul (qsub (qsub St Su) qone) g) u)
        (qmul (qsub (qsub St1 Su1) qone) g)) v) ≐
      qadd (qadd P (qmul (qmul (qsub (qsub St1 Su1) qone) g) u))
        (qmul u (qadd (reducedCombo g v St St1) (reducedCombo (qnegative g) v Su Su1))) :=
  (by ipra_gauss_eq using [reducedCombo] : Γ ⊢[PRAAx]
      qsub P (qmul (qsub (qmul (qmul (qsub (qsub St Su) qone) g) u)
        (qmul (qsub (qsub St1 Su1) qone) g)) v) ≐
      qadd (qadd (qadd P (qmul (qmul (qsub (qsub St1 Su1) qone) g) u))
          (qmul u (qadd (reducedCombo g v St St1) (reducedCombo (qnegative g) v Su Su1))))
        (qmul (qmul (qsub (qsub St1 Su1) qone) g)
          (qsub (qmul v (qsub qone (qmul s u))) (qmul u (qsub qone (qmul (qsub s qone) v)))))).eqTrans
    ((qadd_congr (.eqRefl _) (qmul_congr (.eqRefl _)
        (qsub_congr (qmul_congr (.eqRefl _) (qsub_congr (.eqRefl _) hs))
          (qmul_congr (.eqRefl _) (qsub_congr (.eqRefl _) h1))))).eqTrans
      (by ipra_gauss_eq))

/-- **The reference model without partial fractions at `s = 0`.** If the constant is the value
`κ ≐ G(r1)` of the root-sum form at `s = 1`, the weights are `reducedWeight (1/f) r0 Rt_i` and
`reducedWeight (−1/f) r0 Ru_i`, every root is at distance at least `e/F` from `z` and from `r1`,
`z` is at distance at least `e/F` from `r1` and at least `e₀/F₀` from `r0`, then

  `chartModel K rb κ f r0 Ru Rt z
      = K/(z − rb) + κ/(z − r0) + (1/(z − r0))·(Σ_t W_i/(z − Rt_i) + Σ_u W_i/(z − Ru_i))`. -/
theorem zero_free_eq_reference (K rb κ f r0 Ru Wu Rt Wt z e F e₀ F₀ : PTm n)
    (he : Γ ⊢[PRAAx] le one e) (hF : Γ ⊢[PRAAx] le one F)
    (he₀ : Γ ⊢[PRAAx] le one e₀) (hF₀ : Γ ⊢[PRAAx] le one F₀)
    (hκ : Γ ⊢[PRAAx] κ ≐ logMean f (rootSum Ru (length Ru) (chartOne r0))
      (rootSum Rt (length Rt) (chartOne r0)))
    (hWu : Γ ⊢[PRAAx] reducedFrom Wu Ru (qnegative (reciprocal f)) r0 (length Ru))
    (hWt : Γ ⊢[PRAAx] reducedFrom Wt Rt (reciprocal f) r0 (length Rt))
    (farU : Γ ⊢[PRAAx] factorsApart Ru z e F)
    (farU1 : Γ ⊢[PRAAx] factorsApart Ru (chartOne r0) e F)
    (farT : Γ ⊢[PRAAx] factorsApart Rt z e F)
    (farT1 : Γ ⊢[PRAAx] factorsApart Rt (chartOne r0) e F)
    (far0 : Γ ⊢[PRAAx] lower (qsub z r0) e₀ F₀)
    (far1 : Γ ⊢[PRAAx] lower (qsub z (chartOne r0)) e F) :
    Γ ⊢[PRAAx] chartModel K rb κ f r0 Ru Rt z ≐ zeroFreeModel K rb κ r0 Ru Wu Rt Wt z := by
  have hu := reciprocal_identity_of_lower _ e₀ F₀ he₀ hF₀ far0
  have hv := reciprocal_identity_of_lower _ e F he hF far1
  have cg : Γ ⊢[PRAAx] qsub (qsub z r0) qone ≐ qsub z (chartOne r0) := by ipra_gauss_eq using [chartOne]
  exact (qsub_congr (qmul_congr (.eqRefl K) (reciprocal_congr (by ipra_gauss_eq)))
      (qmul_congr (qsub_congr (.eqRefl _) hκ) (reciprocal_congr cg))).eqTrans
    ((core (qmul K (reciprocal (qsub z rb))) (reciprocal f) (reciprocal (qsub z r0))
        (reciprocal (qsub z (chartOne r0))) (qsub z r0) (rootSum Ru (length Ru) z)
        (rootSum Rt (length Rt) z) (rootSum Ru (length Ru) (chartOne r0))
        (rootSum Rt (length Rt) (chartOne r0)) hu ((qmul_congr cg (.eqRefl _)).eqTrans hv)).eqTrans
      (qadd_congr (qadd_congr (.eqRefl _) (qmul_congr hκ.eqSymm (.eqRefl _)))
        (qmul_congr (.eqRefl _) (qadd_congr
          (reduced_sum_closed Rt Wt (reciprocal f) r0 z (length Rt)
            (reduced_law Rt Wt _ r0 z _ e F he hF (le_refl _) hWt farT farT1 hv)).eqSymm
          (reduced_sum_closed Ru Wu (qnegative (reciprocal f)) r0 z (length Ru)
            (reduced_law Ru Wu _ r0 z _ e F he hF (le_refl _) hWu farU farU1 hv)).eqSymm))))

/-- **The zero-free model, split**: `zeroFreeModel(z) ≐ C(z − r0) − c(z − r0)·(Σ_u(z) − Σ_t(z))`,
with the regular part and the factor of `LastCentreModel.polar_model_split`. -/
theorem zero_free_split (K rb κ f r0 Ru Wu Rt Wt z e F e₀ F₀ : PTm n)
    (he : Γ ⊢[PRAAx] le one e) (hF : Γ ⊢[PRAAx] le one F)
    (he₀ : Γ ⊢[PRAAx] le one e₀) (hF₀ : Γ ⊢[PRAAx] le one F₀)
    (hκ : Γ ⊢[PRAAx] κ ≐ logMean f (rootSum Ru (length Ru) (chartOne r0))
      (rootSum Rt (length Rt) (chartOne r0)))
    (hWu : Γ ⊢[PRAAx] reducedFrom Wu Ru (qnegative (reciprocal f)) r0 (length Ru))
    (hWt : Γ ⊢[PRAAx] reducedFrom Wt Rt (reciprocal f) r0 (length Rt))
    (farU : Γ ⊢[PRAAx] factorsApart Ru z e F)
    (farU1 : Γ ⊢[PRAAx] factorsApart Ru (chartOne r0) e F)
    (farT : Γ ⊢[PRAAx] factorsApart Rt z e F)
    (farT1 : Γ ⊢[PRAAx] factorsApart Rt (chartOne r0) e F)
    (far0 : Γ ⊢[PRAAx] lower (qsub z r0) e₀ F₀)
    (far1 : Γ ⊢[PRAAx] lower (qsub z (chartOne r0)) e F) :
    Γ ⊢[PRAAx] zeroFreeModel K rb κ r0 Ru Wu Rt Wt z ≐
      qsub (regular K (qsub rb r0) κ f (qsub z r0))
        (qmul (factor f (qsub z r0))
          (qsub (rootSum Ru (length Ru) z) (rootSum Rt (length Rt) z))) :=
  (zero_free_eq_reference K rb κ f r0 Ru Wu Rt Wt z e F e₀ F₀ he hF he₀ hF₀ hκ hWu hWt farU farU1
      farT farT1 far0 far1).eqSymm.eqTrans
    (chart_model_split K rb κ f r0 Ru Rt z e F he hF far1)

#print axioms reduced_term
#print axioms reduced_sum_closed
#print axioms zero_free_eq_reference
#print axioms zero_free_split

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.ZeroFreeModelAlgebra
