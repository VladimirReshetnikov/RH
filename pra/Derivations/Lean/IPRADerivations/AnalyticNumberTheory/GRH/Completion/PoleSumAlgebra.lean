import IPRADerivations.AnalyticNumberTheory.GRH.Completion.ModelGermChart
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianFieldTactics
import IPRADerivations.Core.CongruenceTactic

/-!
# The reference model as a weighted pole sum, regular at `s = 1`

## The reference formula

`New/Reduction/Zeros/PrimeError.lean`, lines 56 and 64–65: `G_q = logDerivMean` and the constant
subtracted in `primeRemainder` is `c_q = re G_q(1)`; lines 353–357 (`integral_primeRemainder`): the
transform is `Φ(s) = (G_q(s)/s − G_q(1))/(s − 1)`; lines 395–400: `G_q(1)` is real.
`Lib/Analytic/Landau.lean`, line 229: `Ψ(s) = K/(s − β) − Φ(s)`. With the constant `κ = G_q(1)` the
numerator `G_q(s)/s − κ` vanishes at `s = 1`, so `Φ` and `Ψ` are regular at `s = 1`.

## The algebra

Notation of `ReferenceModelAlgebra`, `WeightedContourTables`, `WeightedContourNode`: the chart
coordinate is `z = s + r0`; the point `s = 0` is `z = r0`, the point `s = 1` is `z = r1 = chartOne r0`,
the point `β` is `z = rb`; the root lists `Ru` (untwisted), `Rt` (twisted) are in chart coordinates;
`g = 1/f`; `S_R(z) = rootSum R N z = Σ_{i<N} 1/(z − R_i)`, and

  `G(z) = logMean f S_u(z) S_t(z) = ((S_t(z) − S_u(z)) − 1)·g`,
  `chartModel K rb κ f r0 Ru Rt z = K/(z − rb) − (G(z)/(z − r0) − κ)/(z − r1)`.

For a pole `p ≠ r0, r1` and a scalar `a` put `poleWeight a r0 p = a·(1/(r0 − p))·(1/(r1 − p))`. In
the plane coordinate `p_s = p − r0` this is `−a/(p_s·(1 − p_s))`: with `a = −g` it is the weight
`c_p = 1/(f·p_s·(1 − p_s))` of a twisted root, with `a = g` the weight `−c_p` of an untwisted root.

* `partial_fraction`: `(1/x)·(1/y) = (1/(y − x))·(1/x − 1/y)`;
* `weighted_term`: for `z ≠ p, r0, r1` and `p ≠ r0, r1`,

      `poleWeight a r0 p·(1/(z − p))
          = a·(1/(z − r0))·((1/(z − r1))·(1/(z − p) − (z − r0)·(1/(r1 − p))) + 1/(r0 − p))`

  (`termForm`); this is the identity
  `1/(p_s(1 − p_s)(s − p_s)) = (1 + s − p_s)/(s(s − p_s)(1 − p_s)) + 1/(p_s·s)` together with
  `1/(s − p_s) − s/(1 − p_s) = −(s − 1)(1 + s − p_s)/((s − p_s)(1 − p_s))`;
* `poleSum P W N z = Σ_{i<N} W_i·(1/(z − P_i))`: the weighted pole sum of a list of poles `P` and a
  list of weights `W` (`pole_term_at`, `pole_sum_succ`);
* `pole_sum_closed`: if `W_i·(1/(z − R_i))` is `termForm a r0 z R_i` for every `i < N`
  (`termLaw`), then by induction on `N`

      `poleSum R W N z = a·(1/(z − r0))·((1/(z − r1))·(S_R(z) − (z − r0)·S_R(r1)) + S_R(r0))`

  (`closedForm`);
* `term_law`: `termLaw` from the weights `W_i ≐ poleWeight a r0 R_i` (`weightsFrom`) and the
  separations of the list from `z`, `r0`, `r1` and of `z` from `r0`, `r1`;
* `regular_eq_reference`: **if `κ ≐ G(r1)`, then**

      `chartModel K rb κ f r0 Ru Rt z
          = Σ_t W_i/(z − Rt_i) + Σ_u W_i/(z − Ru_i) + K/(z − rb) + G(r0)/(z − r0)`

  (`polarModel K rb (G(r0)) r0 Ru Wu Rt Wt z`), with the weights `poleWeight (−g) r0 Rt_i` and
  `poleWeight g r0 Ru_i`. The right side has simple poles at the roots, at `β` and at `s = 0`
  (residue `G(0)`), and no term with a pole at `s = 1`. The statement of the brief,
  `Ψ = K/(s − β) + Σ_p c_p/(s − p) + (κ − Σ_p c_p)/s`, is the same formula:
  `κ − Σ_p c_p = G(1) − Σ_p ε_p/(f p(1 − p)) = −(1 + Σ_p ε_p/p)/f = G(0)`.

Not proved here: the hypotheses of `regular_eq_reference` are `1 ≤ e`, `1 ≤ F`, the equation
`κ ≐ logMean f S_u(r1) S_t(r1)` (`hκ`: the constant is the value `G(1)` of the root-sum form; that
the constant of the continued transform is this value is not derived), the weights (`hWu`, `hWt`),
and the separations `e/F`: of every entry of `Ru` and `Rt` from `z`, from `r0` and from `r1`, and of
`z` from `r0` and from `r1`. Nothing is assumed about `rb` or `f` (the reciprocals `1/(z − rb)`, `1/f`
occur in the same form on both sides).
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PoleSumAlgebra

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GaussianRationalHorner (qadd qmul qzero subst_qadd subst_qmul)
open GaussianRationalMetric (qsub qnegative subst_qsub)
open GaussianRationalReciprocal (reciprocal qone subst_reciprocal)
open GaussianRationalSyntheticDivision (qadd_congr qsub_congr qmul_congr)
open GaussianRationalLowerBounds (lower subst_lower lower_congr reciprocal_identity_of_lower)
open GaussianRationalRootLogDerivative (rootBody rootSum subst_rootSum term_at)
open WeightedContourTables (chartOne subst_chartOne chartPoint chartPole)
open WeightedContourNode (chartModel)
open ReferenceModelAlgebra (logMean referenceValue continued)
open TubeMarksNodes (factorsApart subst_factorsApart factor_at)
open ModelGermPole (reciprocal_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### Partial fractions -/

private theorem ring_one (X Y : PTm n) : Γ ⊢[PRAAx] qmul X Y ≐ qmul (qmul X Y) qone := by
  ipra_gauss_eq

private theorem ring_cross (x y X Y D : PTm n) :
    Γ ⊢[PRAAx] qmul (qmul X Y) (qmul (qsub y x) D) ≐
      qmul D (qsub (qmul X (qmul y Y)) (qmul Y (qmul x X))) := by
  ipra_gauss_eq

private theorem ring_drop (X Y D : PTm n) :
    Γ ⊢[PRAAx] qmul D (qsub (qmul X qone) (qmul Y qone)) ≐ qmul D (qsub X Y) := by
  ipra_gauss_eq

/-- `(1/x)·(1/y) = (1/(y − x))·(1/x − 1/y)`: `X`, `Y`, `D` are inverses of `x`, `y`, `y − x`. -/
theorem partial_fraction (x y X Y D : PTm n) (hx : Γ ⊢[PRAAx] qmul x X ≐ qone)
    (hy : Γ ⊢[PRAAx] qmul y Y ≐ qone) (hD : Γ ⊢[PRAAx] qmul (qsub y x) D ≐ qone) :
    Γ ⊢[PRAAx] qmul X Y ≐ qmul D (qsub X Y) :=
  (ring_one X Y).eqTrans ((qmul_congr (.eqRefl _) hD.eqSymm).eqTrans ((ring_cross x y X Y D).eqTrans
    ((qmul_congr (.eqRefl _) (qsub_congr (qmul_congr (.eqRefl _) hy) (qmul_congr (.eqRefl _) hx))).eqTrans
      (ring_drop X Y D))))

/-! ### One pole -/

/-- `a·(1/(r0 − p))·(1/(r1 − p))`, `r1 = chartOne r0`: in the plane coordinate `p_s = p − r0` this is
`−a/(p_s·(1 − p_s))`. -/
def poleWeight (a r0 p : PTm n) : PTm n :=
  qmul a (qmul (reciprocal (qsub r0 p)) (reciprocal (qsub (chartOne r0) p)))

/-- `a·(u·(v·(S − s·S1) + S0))`. -/
def combo (a u v s S S1 S0 : PTm n) : PTm n :=
  qmul a (qmul u (qadd (qmul v (qsub S (qmul s S1))) S0))

/-- `a·(1/(z − r0))·((1/(z − r1))·(S − (z − r0)·S1) + S0)`. -/
def closedForm (a r0 z S S1 S0 : PTm n) : PTm n :=
  combo a (reciprocal (qsub z r0)) (reciprocal (qsub z (chartOne r0))) (qsub z r0) S S1 S0

/-- The closed form of one pole `p`: `S = 1/(z − p)`, `S1 = 1/(r1 − p)`, `S0 = 1/(r0 − p)`. -/
def termForm (a r0 z p : PTm n) : PTm n :=
  closedForm a r0 z (reciprocal (qsub z p)) (reciprocal (qsub (chartOne r0) p)) (reciprocal (qsub r0 p))

ipra_subst poleWeight
ipra_subst combo
ipra_subst closedForm
ipra_subst termForm

private theorem ring_left (a T0 T1 T : PTm n) :
    Γ ⊢[PRAAx] qmul (qmul a (qmul T0 T1)) T ≐ qmul a (qmul (qmul T0 T1) T) := by
  ipra_gauss_eq

private theorem ring_split (a T0 T1 T : PTm n) :
    Γ ⊢[PRAAx] qmul a (qmul (qmul qone (qsub T0 T1)) T) ≐ qmul a (qsub (qmul T0 T) (qmul T1 T)) := by
  ipra_gauss_eq

private theorem ring_middle (a u v T0 T1 T : PTm n) :
    Γ ⊢[PRAAx] qmul a (qsub (qmul u (qsub T0 T)) (qmul v (qsub T1 T))) ≐
      qmul a (qadd (qsub (qmul (qmul qone (qsub v u)) T) (qmul qone (qmul v T1))) (qmul u T0)) := by
  ipra_gauss_eq

private theorem ring_right (a u v s T0 T1 T : PTm n) :
    Γ ⊢[PRAAx] qmul a (qadd (qsub (qmul (qmul v u) T) (qmul (qmul s u) (qmul v T1))) (qmul u T0)) ≐
      combo a u v s T T1 T0 := by
  ipra_gauss_eq using [combo]

private theorem shift_pole (z p r : PTm n) :
    Γ ⊢[PRAAx] qsub (qsub z p) (qsub r p) ≐ qsub z r := by
  ipra_gauss_eq

private theorem unit_gap (r0 p : PTm n) :
    Γ ⊢[PRAAx] qmul (qsub (qsub (chartOne r0) p) (qsub r0 p)) qone ≐ qone := by
  ipra_gauss_eq using [chartOne]

private theorem unit_step (z r0 : PTm n) :
    Γ ⊢[PRAAx] qmul (qsub (qsub z r0) (qsub z (chartOne r0))) qone ≐ qone := by
  ipra_gauss_eq using [chartOne]

/-- **One weighted pole in closed form.** For `z ≠ p, r0, r1` and `p ≠ r0, r1`:
`poleWeight a r0 p·(1/(z − p)) = termForm a r0 z p`. -/
theorem weighted_term (a z p r0 : PTm n)
    (hT : Γ ⊢[PRAAx] qmul (qsub z p) (reciprocal (qsub z p)) ≐ qone)
    (hT0 : Γ ⊢[PRAAx] qmul (qsub r0 p) (reciprocal (qsub r0 p)) ≐ qone)
    (hT1 : Γ ⊢[PRAAx] qmul (qsub (chartOne r0) p) (reciprocal (qsub (chartOne r0) p)) ≐ qone)
    (hu : Γ ⊢[PRAAx] qmul (qsub z r0) (reciprocal (qsub z r0)) ≐ qone)
    (hv : Γ ⊢[PRAAx] qmul (qsub z (chartOne r0)) (reciprocal (qsub z (chartOne r0))) ≐ qone) :
    Γ ⊢[PRAAx] qmul (poleWeight a r0 p) (reciprocal (qsub z p)) ≐ termForm a r0 z p :=
  let f1 := partial_fraction (qsub r0 p) (qsub z p) (reciprocal (qsub r0 p)) (reciprocal (qsub z p))
    (reciprocal (qsub z r0)) hT0 hT ((qmul_congr (shift_pole z p r0) (.eqRefl _)).eqTrans hu)
  let f2 := partial_fraction (qsub (chartOne r0) p) (qsub z p) (reciprocal (qsub (chartOne r0) p))
    (reciprocal (qsub z p)) (reciprocal (qsub z (chartOne r0))) hT1 hT
    ((qmul_congr (shift_pole z p (chartOne r0)) (.eqRefl _)).eqTrans hv)
  let f3 := partial_fraction (qsub r0 p) (qsub (chartOne r0) p) (reciprocal (qsub r0 p))
    (reciprocal (qsub (chartOne r0) p)) qone hT0 hT1 (unit_gap r0 p)
  let f4 := partial_fraction (qsub z (chartOne r0)) (qsub z r0) (reciprocal (qsub z (chartOne r0)))
    (reciprocal (qsub z r0)) qone hv hu (unit_step z r0)
  (ring_left a _ _ _).eqTrans ((qmul_congr (.eqRefl a) (qmul_congr f3 (.eqRefl _))).eqTrans
    ((ring_split a _ _ _).eqTrans ((qmul_congr (.eqRefl a) (qsub_congr f1 f2)).eqTrans
      ((ring_middle a _ _ _ _ _).eqTrans
        ((qmul_congr (.eqRefl a) (qadd_congr (qsub_congr (qmul_congr f4.eqSymm (.eqRefl _))
            (qmul_congr hu.eqSymm (.eqRefl _))) (.eqRefl _))).eqTrans
          (ring_right a _ _ (qsub z r0) _ _ _))))))

/-! ### The weighted pole sum -/

/-- The summand `W_i·(1/(z − P_i))` at the index `var 0` and the datum `var 1 = ((P, W), z)`. -/
def weightBody : PTm 2 :=
  qmul (entry (sndT (fstT (var 1))) (var 0))
    (reciprocal (qsub (sndT (var 1)) (entry (fstT (fstT (var 1))) (var 0))))

/-- `Σ_{i<N} W_i·(1/(z − P_i))`: the weighted pole sum of the poles `P` with the weights `W`. -/
def poleSum (P W N z : PTm n) : PTm n :=
  GaussianRationalFiniteSum.sum weightBody N (pairT (pairT P W) z)

ipra_subst poleSum

theorem pole_term_at (P W z i : PTm n) :
    Γ ⊢[PRAAx] inst2 weightBody i (pairT (pairT P W) z) ≐
      qmul (entry W i) (reciprocal (qsub z (entry P i))) := by
  simp only [weightBody, inst2, subst_qmul, subst_reciprocal, subst_qsub, subst_entry, subst_fstT,
    subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  ipra_congr (qmul (entry (var 0) (var 1)) (reciprocal (qsub (var 2) (entry (var 3) (var 4)))) : PTm 5)
    with [(congrSnd (fst_pair (pairT P W) z)).eqTrans (snd_pair P W), .eqRefl i, snd_pair (pairT P W) z,
      (congrFst (fst_pair (pairT P W) z)).eqTrans (fst_pair P W), .eqRefl i]

theorem pole_sum_zero (P W z : PTm n) : Γ ⊢[PRAAx] poleSum P W zero z ≐ qzero :=
  GaussianRationalFiniteSum.sum_zero weightBody (pairT (pairT P W) z)

theorem pole_sum_succ (P W k z : PTm n) :
    Γ ⊢[PRAAx] poleSum P W (succ k) z ≐
      qadd (poleSum P W k z) (qmul (entry W k) (reciprocal (qsub z (entry P k)))) :=
  (GaussianRationalFiniteSum.sum_succ weightBody k (pairT (pairT P W) z)).eqTrans
    (qadd_congr (.eqRefl _) (pole_term_at P W z k))

theorem pole_sum_congr {P W N z z' : PTm n} (hz : Γ ⊢[PRAAx] z ≐ z') :
    Γ ⊢[PRAAx] poleSum P W N z ≐ poleSum P W N z' := by
  ipra_congr (poleSum (var 0) (var 1) (var 2) (var 3) : PTm 4)
    with [.eqRefl P, .eqRefl W, .eqRefl N, hz]

private theorem root_sum_succ (R k z : PTm n) :
    Γ ⊢[PRAAx] rootSum R (succ k) z ≐ qadd (rootSum R k z) (reciprocal (qsub z (entry R k))) :=
  (GaussianRationalFiniteSum.sum_succ rootBody k (pairT R z)).eqTrans
    (qadd_congr (.eqRefl _) (term_at R z k))

/-! ### The pole sum of a root list in closed form -/

private theorem combo_add (a u v s S S1 S0 T T1 T0 : PTm n) :
    Γ ⊢[PRAAx] qadd (combo a u v s S S1 S0) (combo a u v s T T1 T0) ≐
      combo a u v s (qadd S T) (qadd S1 T1) (qadd S0 T0) := by
  ipra_gauss_eq using [combo]

private theorem combo_zero (a u v s : PTm n) :
    Γ ⊢[PRAAx] qzero ≐ combo a u v s qzero qzero qzero := by
  ipra_gauss_eq using [combo]

theorem closed_form_congr {a r0 z S S' S1 S1' S0 S0' : PTm n} (h : Γ ⊢[PRAAx] S ≐ S')
    (h1 : Γ ⊢[PRAAx] S1 ≐ S1') (h0 : Γ ⊢[PRAAx] S0 ≐ S0') :
    Γ ⊢[PRAAx] closedForm a r0 z S S1 S0 ≐ closedForm a r0 z S' S1' S0' := by
  ipra_congr (closedForm (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) : PTm 6)
    with [.eqRefl a, .eqRefl r0, .eqRefl z, h, h1, h0]

/-- Every summand `i < N` of the pole sum is in closed form. -/
def termLaw (R W a r0 z N : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift N) ⟶
    qmul (entry (Syn.shift W) (var 0)) (reciprocal (qsub (Syn.shift z) (entry (Syn.shift R) (var 0)))) ≐
      termForm (Syn.shift a) (Syn.shift r0) (Syn.shift z) (entry (Syn.shift R) (var 0)))

ipra_subst termLaw [Syn.shift_subst, Syn.subst_shift]

theorem term_law_at (R W a r0 z N i : PTm n) (h : Γ ⊢[PRAAx] termLaw R W a r0 z N)
    (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] qmul (entry W i) (reciprocal (qsub z (entry R i))) ≐ termForm a r0 z (entry R i) := by
  ipra_elim h at i with [hi] using [termLaw]

/-- The statement of the induction: the pole sum of the first `k ≤ N` entries in closed form. -/
def sumLaw (R W a r0 z N k : PTm n) : Fm PTm n :=
  le k N ⟶ poleSum R W k z ≐
    closedForm a r0 z (rootSum R k z) (rootSum R k (chartOne r0)) (rootSum R k r0)

ipra_subst sumLaw

theorem sum_law_zero (R W a r0 z : PTm n) :
    Γ ⊢[PRAAx] poleSum R W zero z ≐
      closedForm a r0 z (rootSum R zero z) (rootSum R zero (chartOne r0)) (rootSum R zero r0) :=
  (pole_sum_zero R W z).eqTrans
    ((combo_zero a (reciprocal (qsub z r0)) (reciprocal (qsub z (chartOne r0))) (qsub z r0)).eqTrans
      (closed_form_congr (GaussianRationalFiniteSum.sum_zero rootBody (pairT R z)).eqSymm
        (GaussianRationalFiniteSum.sum_zero rootBody (pairT R (chartOne r0))).eqSymm
        (GaussianRationalFiniteSum.sum_zero rootBody (pairT R r0)).eqSymm))

theorem sum_law_step (R W a r0 z N k : PTm n) (terms : Γ ⊢[PRAAx] termLaw R W a r0 z N)
    (hk : Γ ⊢[PRAAx] lt k N) (ih : Γ ⊢[PRAAx] sumLaw R W a r0 z N k) :
    Γ ⊢[PRAAx] poleSum R W (succ k) z ≐
      closedForm a r0 z (rootSum R (succ k) z) (rootSum R (succ k) (chartOne r0))
        (rootSum R (succ k) r0) :=
  (pole_sum_succ R W k z).eqTrans
    ((qadd_congr (Prf.impE ih (le_trans (le_succ_self k) hk)) (term_law_at R W a r0 z N k terms hk)).eqTrans
      ((combo_add a (reciprocal (qsub z r0)) (reciprocal (qsub z (chartOne r0))) (qsub z r0)
          _ _ _ _ _ _).eqTrans
        (closed_form_congr (root_sum_succ R k z).eqSymm (root_sum_succ R k (chartOne r0)).eqSymm
          (root_sum_succ R k r0).eqSymm)))

/-- **The weighted pole sum of a root list in closed form**:
`Σ_{i<N} W_i/(z − R_i) = a·(1/(z − r0))·((1/(z − r1))·(S(z) − (z − r0)·S(r1)) + S(r0))`,
`S = rootSum R N`. -/
theorem pole_sum_closed (R W a r0 z N : PTm n) (terms : Γ ⊢[PRAAx] termLaw R W a r0 z N) :
    Γ ⊢[PRAAx] poleSum R W N z ≐
      closedForm a r0 z (rootSum R N z) (rootSum R N (chartOne r0)) (rootSum R N r0) := by
  have hs : Γ.map Fm.shift ⊢[PRAAx] termLaw (Syn.shift R) (Syn.shift W) (Syn.shift a) (Syn.shift r0)
      (Syn.shift z) (Syn.shift N) := by
    simpa only [Fm.shift, subst_termLaw, Syn.shift] using terms.shift
  have all : Γ ⊢[PRAAx] .all (sumLaw (Syn.shift R) (Syn.shift W) (Syn.shift a) (Syn.shift r0)
      (Syn.shift z) (Syn.shift N) (var 0)) := by
    ipra_qfind (⟨le_QF _ _, trivial⟩) [subst_sumLaw]
    · exact .impI (sum_law_zero R W a r0 z).wk
    · exact .impI (sum_law_step _ _ _ _ _ _ _ hs.wk.wk Prf.hyp0 Prf.hyp1)
  have p : Γ ⊢[PRAAx] sumLaw R W a r0 z N N := by
    simpa only [subst_sumLaw, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using all.allE N
  exact .impE p (le_refl _)

/-! ### The weights of a root list -/

/-- `W_i ≐ poleWeight a r0 R_i` for every `i < N`. -/
def weightsFrom (W R a r0 N : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift N) ⟶
    entry (Syn.shift W) (var 0) ≐ poleWeight (Syn.shift a) (Syn.shift r0) (entry (Syn.shift R) (var 0)))

ipra_subst weightsFrom [Syn.shift_subst, Syn.subst_shift]

theorem weights_at (W R a r0 N i : PTm n) (h : Γ ⊢[PRAAx] weightsFrom W R a r0 N)
    (hi : Γ ⊢[PRAAx] lt i N) : Γ ⊢[PRAAx] entry W i ≐ poleWeight a r0 (entry R i) := by
  ipra_elim h at i with [hi] using [weightsFrom]

/-- **The summands in closed form**, from the weights and the separations. -/
theorem term_law (R W a r0 z N e F : PTm n) (he : Γ ⊢[PRAAx] le one e) (hF : Γ ⊢[PRAAx] le one F)
    (hN : Γ ⊢[PRAAx] le N (length R)) (hW : Γ ⊢[PRAAx] weightsFrom W R a r0 N)
    (farZ : Γ ⊢[PRAAx] factorsApart R z e F) (far0 : Γ ⊢[PRAAx] factorsApart R r0 e F)
    (far1 : Γ ⊢[PRAAx] factorsApart R (chartOne r0) e F)
    (hu : Γ ⊢[PRAAx] qmul (qsub z r0) (reciprocal (qsub z r0)) ≐ qone)
    (hv : Γ ⊢[PRAAx] qmul (qsub z (chartOne r0)) (reciprocal (qsub z (chartOne r0))) ≐ qone) :
    Γ ⊢[PRAAx] termLaw R W a r0 z N := by
  unfold termLaw
  ipra_enter [hi] with [he, hF, hN, hW, farZ, far0, far1, hu, hv]
  have hl := le_trans hi hN
  exact (qmul_congr (weights_at _ _ _ _ _ (var 0) hW hi) (.eqRefl _)).eqTrans
    (weighted_term _ _ _ _
      (reciprocal_identity_of_lower _ _ _ he hF (factor_at _ _ _ _ (var 0) farZ hl))
      (reciprocal_identity_of_lower _ _ _ he hF (factor_at _ _ _ _ (var 0) far0 hl))
      (reciprocal_identity_of_lower _ _ _ he hF (factor_at _ _ _ _ (var 0) far1 hl)) hu hv)

/-! ### The reference model -/

/-- The model with its poles displayed:
`Σ_t W_i/(z − Rt_i) + Σ_u W_i/(z − Ru_i) + K/(z − rb) + ρ/(z − r0)`. -/
def polarModel (K rb ρ r0 Ru Wu Rt Wt z : PTm n) : PTm n :=
  qadd (qadd (qadd (poleSum Rt Wt (length Rt) z) (poleSum Ru Wu (length Ru) z))
      (qmul K (reciprocal (qsub z rb))))
    (qmul ρ (reciprocal (qsub z r0)))

ipra_subst polarModel [subst_length]

private theorem core_expand (P g u v s Su St Su1 St1 Su0 St0 : PTm n) :
    Γ ⊢[PRAAx]
      qsub P (qmul (qsub (qmul (qmul (qsub (qsub St Su) qone) g) u)
        (qmul (qsub (qsub St1 Su1) qone) g)) v) ≐
      qadd (qadd (qadd (qadd (combo (qnegative g) u v s St St1 St0) (combo g u v s Su Su1 Su0)) P)
          (qmul (qmul (qsub (qsub St0 Su0) qone) g) u))
        (qadd (qsub (qmul (qmul g v) (qmul (qsub St1 Su1) (qsub qone (qmul s u))))
            (qmul (qmul g v) (qsub qone (qmul s u))))
          (qmul (qmul g u) (qsub qone (qmul (qsub s qone) v)))) := by
  ipra_gauss_eq using [combo]

private theorem core_absorb (Y1 Y2 A B D1 : PTm n) :
    Γ ⊢[PRAAx] qadd (qadd Y1 Y2)
        (qadd (qsub (qmul A (qmul D1 (qsub qone qone))) (qmul A (qsub qone qone)))
          (qmul B (qsub qone qone))) ≐ qadd Y1 Y2 := by
  ipra_gauss_eq

/-- The reference formula against the closed forms of the two pole sums, for `s ≠ 0, 1`
(`u = 1/s`, `v = 1/(s − 1)`). -/
private theorem core (P g u v s Su St Su1 St1 Su0 St0 : PTm n)
    (hs : Γ ⊢[PRAAx] qmul s u ≐ qone) (h1 : Γ ⊢[PRAAx] qmul (qsub s qone) v ≐ qone) :
    Γ ⊢[PRAAx]
      qsub P (qmul (qsub (qmul (qmul (qsub (qsub St Su) qone) g) u)
        (qmul (qsub (qsub St1 Su1) qone) g)) v) ≐
      qadd (qadd (qadd (combo (qnegative g) u v s St St1 St0) (combo g u v s Su Su1 Su0)) P)
        (qmul (qmul (qsub (qsub St0 Su0) qone) g) u) :=
  (core_expand P g u v s Su St Su1 St1 Su0 St0).eqTrans
    ((qadd_congr (.eqRefl _) (qadd_congr
        (qsub_congr (qmul_congr (.eqRefl _) (qmul_congr (.eqRefl _) (qsub_congr (.eqRefl _) hs)))
          (qmul_congr (.eqRefl _) (qsub_congr (.eqRefl _) hs)))
        (qmul_congr (.eqRefl _) (qsub_congr (.eqRefl _) h1)))).eqTrans
      (core_absorb _ _ (qmul g v) (qmul g u) (qsub St1 Su1)))

private theorem chart_gap (z r0 : PTm n) :
    Γ ⊢[PRAAx] qsub (qsub z r0) qone ≐ qsub z (chartOne r0) := by
  ipra_gauss_eq using [chartOne]

private theorem chart_pole_gap (z r0 rb : PTm n) :
    Γ ⊢[PRAAx] qsub (qsub z r0) (qsub rb r0) ≐ qsub z rb := by
  ipra_gauss_eq

/-- **The reference model is a weighted pole sum, regular at `s = 1`.** If the constant is the
value `κ ≐ G(r1)` of the root-sum form at `s = 1`, the weights are `poleWeight (−1/f) r0 Rt_i` and
`poleWeight (1/f) r0 Ru_i`, every root is at distance at least `e/F` from `z`, `r0`, `r1`, and `z`
is at distance at least `e/F` from `r0` and `r1`, then

  `chartModel K rb κ f r0 Ru Rt z
      = Σ_t W_i/(z − Rt_i) + Σ_u W_i/(z − Ru_i) + K/(z − rb) + G(r0)/(z − r0)`. -/
theorem regular_eq_reference (K rb κ f r0 Ru Wu Rt Wt z e F : PTm n)
    (he : Γ ⊢[PRAAx] le one e) (hF : Γ ⊢[PRAAx] le one F)
    (hκ : Γ ⊢[PRAAx] κ ≐ logMean f (rootSum Ru (length Ru) (chartOne r0))
      (rootSum Rt (length Rt) (chartOne r0)))
    (hWu : Γ ⊢[PRAAx] weightsFrom Wu Ru (reciprocal f) r0 (length Ru))
    (hWt : Γ ⊢[PRAAx] weightsFrom Wt Rt (qnegative (reciprocal f)) r0 (length Rt))
    (farU : Γ ⊢[PRAAx] factorsApart Ru z e F) (farU0 : Γ ⊢[PRAAx] factorsApart Ru r0 e F)
    (farU1 : Γ ⊢[PRAAx] factorsApart Ru (chartOne r0) e F)
    (farT : Γ ⊢[PRAAx] factorsApart Rt z e F) (farT0 : Γ ⊢[PRAAx] factorsApart Rt r0 e F)
    (farT1 : Γ ⊢[PRAAx] factorsApart Rt (chartOne r0) e F)
    (far0 : Γ ⊢[PRAAx] lower (qsub z r0) e F)
    (far1 : Γ ⊢[PRAAx] lower (qsub z (chartOne r0)) e F) :
    Γ ⊢[PRAAx] chartModel K rb κ f r0 Ru Rt z ≐
      polarModel K rb (logMean f (rootSum Ru (length Ru) r0) (rootSum Rt (length Rt) r0)) r0
        Ru Wu Rt Wt z := by
  have hu := reciprocal_identity_of_lower _ e F he hF far0
  have hv := reciprocal_identity_of_lower _ e F he hF far1
  have pu := pole_sum_closed Ru Wu (reciprocal f) r0 z (length Ru)
    (term_law Ru Wu _ r0 z _ e F he hF (le_refl _) hWu farU farU0 farU1 hu hv)
  have pt := pole_sum_closed Rt Wt (qnegative (reciprocal f)) r0 z (length Rt)
    (term_law Rt Wt _ r0 z _ e F he hF (le_refl _) hWt farT farT0 farT1 hu hv)
  have mid := core (qmul K (reciprocal (qsub z rb))) (reciprocal f) (reciprocal (qsub z r0))
    (reciprocal (qsub z (chartOne r0))) (qsub z r0) (rootSum Ru (length Ru) z)
    (rootSum Rt (length Rt) z) (rootSum Ru (length Ru) (chartOne r0))
    (rootSum Rt (length Rt) (chartOne r0)) (rootSum Ru (length Ru) r0) (rootSum Rt (length Rt) r0)
    hu ((qmul_congr (chart_gap z r0) (.eqRefl _)).eqTrans hv)
  have start : Γ ⊢[PRAAx] chartModel K rb κ f r0 Ru Rt z ≐
      qsub (qmul K (reciprocal (qsub z rb)))
        (qmul (qsub (qmul (qmul (qsub (qsub (rootSum Rt (length Rt) z) (rootSum Ru (length Ru) z)) qone)
            (reciprocal f)) (reciprocal (qsub z r0)))
          (qmul (qsub (qsub (rootSum Rt (length Rt) (chartOne r0))
            (rootSum Ru (length Ru) (chartOne r0))) qone) (reciprocal f)))
          (reciprocal (qsub z (chartOne r0)))) :=
    qsub_congr (qmul_congr (.eqRefl K) (reciprocal_congr (chart_pole_gap z r0 rb)))
      (qmul_congr (qsub_congr (.eqRefl _) hκ) (reciprocal_congr (chart_gap z r0)))
  exact start.eqTrans (mid.eqTrans
    (qadd_congr (qadd_congr (qadd_congr pt.eqSymm pu.eqSymm) (.eqRefl _)) (.eqRefl _)))

#print axioms partial_fraction
#print axioms weighted_term
#print axioms pole_sum_closed
#print axioms regular_eq_reference

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PoleSumAlgebra
