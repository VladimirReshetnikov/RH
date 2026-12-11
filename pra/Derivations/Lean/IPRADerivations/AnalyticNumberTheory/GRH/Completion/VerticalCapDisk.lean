import IPRADerivations.AnalyticNumberTheory.GRH.Completion.VerticalCapColumns
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.WideTransformCap

/-!
# The cap of the vertical charts on a disk, by domination by the real window

Notation of `VerticalCapColumns`. The chart of the stage `t` of the window along a path,
`buffer (verticalWeight W a Kp) (lift a) d N (t, x)`, i.e.
`ζ ↦ Σ_{i<N} W_i·λ_i^t·E_{d+1}(ζ·a_i)`, is capped by `VerticalMassHalf.mass_half_cap` with
`(mass)·3^R`, `R ≥ |a_i|`. Here it is capped by a constant multiple of a cap of the REAL window
`(W, b)` (`a_i = v·b_i`, `v` purely imaginary, `|v| ≤ 1/2`), with no `R` in the constant.

The cap of the real window is taken in the form of a table of its moments
`m_j = column (matrix W b) j N x`:

  `WideCapCoefficients.columnCaps W b N (d+1) x A 1`:   `m_j ≤ A/2^j` for `j ≤ d`.

`VerticalCapColumns.vertical_coefficient_cap` turns it into `|c_j| ≤ 3·A/4^j` for the coefficients
of the vertical chart, and a polynomial with such coefficients is at most `2·(3·A)` on `|ζ| ≤ 2`.

## Results

* `decayCaps R d A` (`|c_j(R)| ≤ A/4^j` for `j ≤ d`), `decay_point`, `decay_disk_cap`,
  `decay_inner_cap`: a polynomial of degree `d` with these coefficients is at most `2·A` on
  `|h| ≤ 2`, hence on `|h| ≤ 3/4` (`WideTransformCap.disk_cap_of_quarter_caps` with an arbitrary
  numerator `A` in place of `B+1`, and any cap `Aw ≥ 2·A`);
* `vert_decay_caps`: `decayCaps` of the vertical chart of the stage `t` with `3·A`;
* `vert_buffer_dominated_wide`: **`diskCap (vertical chart of the stage t) 2 1 Aw 1` for every
  `Aw ≥ 6·A`** (the disk `|ζ| ≤ 2`, the radius asked by `VerticalAgreementModel.germSide`);
* `vert_buffer_dominated_cap`: the same on `|ζ| ≤ 3/4` (the radius asked by
  `AgreementChainModel.chartSide`);
* `vert_window_dominated_cap`, `vert_window_dominated_wide`: the two statements for
  `VerticalWindowFamily.vertWindow W a Nw Kp` at `(t, qd, x)`; the table is needed for `j ≤ Kp(x)`,
  the degree of the vertical chart;
* `turned_window_dominated_cap`: the first for the argument program
  `VerticalTurnArguments.turnedArgument u b` (no hypothesis `turnedTerms`);
* the table of the real moments from other forms of a cap of the real window:
  `column_caps_restrict` (a table up to `J` is a table up to every `J' ≤ J`: the real degree may
  exceed the vertical one), `column_caps_of_quarter` (from
  `WideTransformCap.quarterCaps (buffer W b d N x) d B`, with `A = B+1`), `column_caps_of_disk`
  (from `diskCap (buffer W b d N x) ρ 1 B 1`, `2 ≤ ρ`, with `A = B`, by the Cauchy estimate).

Not proved here (named hypotheses): those of `VerticalCapColumns.vertical_column_dominated`
(`1 ≤ R`, `Kp(x) ≐ anchorDegree R q`, `t ≤ 2^q`, `positiveTerms W`, `positiveTerms b`,
`turnedTerms a b N x v`, `imaginary v`, `|v| ≤ 1/2`, `|a_i(x)| ≤ R`), the table of the real moments
up to the degree of the vertical chart, and `6·A ≤ Aw`. The route is through coefficients, so the
real window is used at twice the real displacement: the disk `|ζ| ≤ 2` with `|v| ≤ 1/2` is the real
displacement `1`, and the table `m_j ≤ A/2^j` is a cap of the real window at the displacement `2`.
The sharper node-wise form `|E_K(z)| ≤ E_K(|z|)` (the real window at the displacement `|ζ·v|`
itself) is not derived.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.VerticalCapDisk

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GaussianBalancedRadiusSyntax (coefficient)
open GaussianBivariatePowerExpansion (evaluate_power_sum)
open GaussianCoefficientNameBounds (unit subst_unit unit_positive bounded_radius_mono)
open GaussianDominantPairAlgebra (radiusPoint subst_radiusPoint)
open GaussianExponentialImaginaryAxis (imaginary subst_imaginary)
open GaussianPositiveRealArithmetic (positiveTerms subst_positiveTerms)
open GaussianRationalFiniteSum (sum_canonical)
open GaussianRationalFubini (column)
open GaussianRationalHorner (evaluate canonical_congr)
open GaussianRationalMetric (bounded subst_bounded)
open GaussianRationalPowerExpansion (termBody term_body_at)
open GaussianRationalReciprocal (bound_congr bounded_product bounded_power)
open GaussianUniformFiniteSumBound (summandsBounded subst_summandsBounded)
open FinitePolePilotChain (diskCap subst_diskCap disk_cap_at)
open PrimeRemainderCauchyScaledCircle (evaluatedCircle subst_evaluatedCircle coefficient_bound)
open PrimeRemainderLaplaceCoefficientBuffer (buffer buffer_length coefficient_at subst_buffer)
open PrimeRemainderPositiveLaplaceMoments (matrix)
open PrimeRemainderTwoRadiusSum (decayingRows decaying_sum)
open AnchorGermOverlap (anchorDegree subst_anchorDegree)
open WideTransformCharts (lift)
open WideTransformCap (quarterCaps subst_quarterCaps quarter_at)
open WideCapCoefficients (columnCaps subst_columnCaps caps_at disk_circle disk_cap_mono)
open VerticalWindowFamily (verticalWeight vertWindow vert_window_at)
open VerticalTurnArguments (turnedArgument turnedTerms subst_turnedTerms turned_argument_terms)
open VerticalCapColumns (vertical_coefficient_cap)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### A polynomial with coefficients `|c_j| ≤ A/4^j` on the disk of radius two -/

/-- `|c_j(R)| ≤ A/4^j` for every `j ≤ d`. -/
def decayCaps (R d A : PTm n) : Fm PTm n := .all
  (lt (var 0) (succ (Syn.shift d)) ⟶
    bounded (coefficient (Syn.shift R) (Syn.shift d) (var 0)) (Syn.shift A) (unit (two*var 0)))
ipra_subst decayCaps [Syn.shift_subst,Syn.subst_shift]

theorem decay_at (R d A j : PTm n) (h : Γ ⊢[PRAAx] decayCaps R d A)
    (hj : Γ ⊢[PRAAx] lt j (succ d)) :
    Γ ⊢[PRAAx] bounded (coefficient R d j) A (unit (two*j)) := by
  ipra_elim h at j with [hj] using [decayCaps]

private theorem decay_term (R d A h j : PTm n) (caps : Γ ⊢[PRAAx] decayCaps R d A)
    (hh : Γ ⊢[PRAAx] bounded h two one) (hj : Γ ⊢[PRAAx] lt j (succ d)) :
    Γ ⊢[PRAAx] bounded (inst2 termBody j (GaussianRationalPowerExpansion.data R d h)) A
      (one*unit j) := by
  have e2 : Γ ⊢[PRAAx] unit (two*j) ≐ unit j*unit j :=
    (congrAp2 powF (by ipra_ring : Γ ⊢[PRAAx] two*j ≐ j+j) (.eqRefl two)).eqTrans (pw_add two j j)
  exact bound_congr (term_body_at R d h j).eqSymm (.eqRefl _) (.eqRefl _)
    (bounded_radius_mono _ _ _ _ _ (by dsimp only [unit]; ipra_pos) (by dsimp only [unit]; ipra_pos)
      (by dsimp only [unit]; dsimp only [unit] at e2; ipra_rw [e2, LeanProofs.IPRA.AnalyticNumberTheory.Order.pw_one_base j]; ipra_le 0)
      (bounded_product _ _ _ _ _ _ (unit_positive (two*j)) (by ipra_pos) (decay_at R d A j caps hj)
        (bounded_power h two one j (le_refl one) hh)))

/-- One point: `|R(h)| ≤ 2·A` for `|h| ≤ 2`. -/
theorem decay_point (R d A h : PTm n) (hR : Γ ⊢[PRAAx] length R ≐ succ d)
    (caps : Γ ⊢[PRAAx] decayCaps R d A) (hh : Γ ⊢[PRAAx] bounded h two one) :
    Γ ⊢[PRAAx] bounded (evaluate R h) (two*A) one :=
  bound_congr (evaluate_power_sum R d h hR).eqSymm (.eqRefl _) (.eqRefl _)
    (decaying_sum termBody (succ d) (GaussianRationalPowerExpansion.data R d h) A one (le_refl one) (by
      unfold decayingRows
      ipra_enter [hj] with [caps,hh] using [subst_decayCaps,GaussianRationalPowerExpansion.subst_data]
      exact decay_term _ _ _ _ (var 0) caps hh hj))

/-- **Disk of radius two.** A polynomial of degree `d` with `|c_j| ≤ A/4^j` is bounded by every
`Aw ≥ 2·A` on `|h| ≤ 2`. -/
theorem decay_disk_cap (R d A Aw : PTm n) (hR : Γ ⊢[PRAAx] length R ≐ succ d)
    (caps : Γ ⊢[PRAAx] decayCaps R d A) (hAw : Γ ⊢[PRAAx] le (two*A) Aw) :
    Γ ⊢[PRAAx] diskCap R two one Aw one := by
  unfold diskCap
  ipra_enter [hh] with [hR,caps,hAw] using [subst_length,subst_decayCaps]
  exact bounded_radius_mono _ _ _ _ _ (le_refl one) (le_refl one) (by ipra_le!)
    (decay_point _ _ _ (var 0) hR caps hh)

/-- The same on the disk `|h| ≤ 3/4`. -/
theorem decay_inner_cap (R d A Aw : PTm n) (hR : Γ ⊢[PRAAx] length R ≐ succ d)
    (caps : Γ ⊢[PRAAx] decayCaps R d A) (hAw : Γ ⊢[PRAAx] le (two*A) Aw) :
    Γ ⊢[PRAAx] diskCap R (num 3) (num 4) Aw one := by
  unfold diskCap
  ipra_enter [hh] with [hR,caps,hAw] using [subst_length,subst_decayCaps,
    LeanProofs.IPRA.PTm.subst_num]
  exact bounded_radius_mono _ _ _ _ _ (le_refl one) (le_refl one) (by ipra_le!)
    (decay_point _ _ _ (var 0) hR caps
      (bounded_radius_mono _ _ _ _ _ (by ipra_pos) (le_refl one) (by ipra_le!) hh))

/-! ### The vertical chart -/

/-- The coefficients of the vertical chart of the stage `t` satisfy `|c_j| ≤ 3·A/4^j`. -/
theorem vert_decay_caps (W a b : PTm 2) (Kp : PTm 1) (N d t x v R q A : PTm n)
    (hR : Γ ⊢[PRAAx] le one R) (hK : Γ ⊢[PRAAx] inst1 Kp x ≐ anchorDegree R q)
    (ht : Γ ⊢[PRAAx] le t (pw two q))
    (posW : Γ ⊢[PRAAx] positiveTerms W N x) (posB : Γ ⊢[PRAAx] positiveTerms b N x)
    (turned : Γ ⊢[PRAAx] turnedTerms a b N x v)
    (hv : Γ ⊢[PRAAx] imaginary v) (hU : Γ ⊢[PRAAx] bounded v one two)
    (rowsA : Γ ⊢[PRAAx] summandsBounded a N x R one)
    (caps : Γ ⊢[PRAAx] columnCaps W b N (succ d) x A one) :
    Γ ⊢[PRAAx] decayCaps (buffer (verticalWeight W a Kp) (lift a) d N (pairT t x)) d (num 3*A) := by
  unfold decayCaps
  ipra_enter [hj] with [hR, hK, ht, posW, posB, turned, hv, hU, rowsA, caps] using
    [subst_summandsBounded, subst_pairT, subst_imaginary, subst_anchorDegree, subst_positiveTerms,
      subst_turnedTerms, subst_bounded, subst_columnCaps, subst_buffer,
      LeanProofs.IPRA.PTm.subst_num]
  exact vertical_coefficient_cap W a b Kp _ _ (var 0) _ _ _ _ _ _ hR hK ht posW posB turned hv hU
    rowsA caps hj

/-- **The vertical chart of the stage `t` on the disk `|ζ| ≤ 2`**: capped by every `Aw ≥ 6·A`,
`A` the constant of the table `m_j ≤ A/2^j` of the real moments. -/
theorem vert_buffer_dominated_wide (W a b : PTm 2) (Kp : PTm 1) (N d t x v R q A Aw : PTm n)
    (hR : Γ ⊢[PRAAx] le one R) (hK : Γ ⊢[PRAAx] inst1 Kp x ≐ anchorDegree R q)
    (ht : Γ ⊢[PRAAx] le t (pw two q))
    (posW : Γ ⊢[PRAAx] positiveTerms W N x) (posB : Γ ⊢[PRAAx] positiveTerms b N x)
    (turned : Γ ⊢[PRAAx] turnedTerms a b N x v)
    (hv : Γ ⊢[PRAAx] imaginary v) (hU : Γ ⊢[PRAAx] bounded v one two)
    (rowsA : Γ ⊢[PRAAx] summandsBounded a N x R one)
    (caps : Γ ⊢[PRAAx] columnCaps W b N (succ d) x A one)
    (hAw : Γ ⊢[PRAAx] le (num 6*A) Aw) :
    Γ ⊢[PRAAx] diskCap (buffer (verticalWeight W a Kp) (lift a) d N (pairT t x)) two one Aw one :=
  decay_disk_cap _ d (num 3*A) Aw (buffer_length _ _ d N _)
    (vert_decay_caps W a b Kp N d t x v R q A hR hK ht posW posB turned hv hU rowsA caps)
    (by ipra_le!)

/-- **The vertical chart of the stage `t` on the disk `|ζ| ≤ 3/4`**: capped by every `Aw ≥ 6·A`. -/
theorem vert_buffer_dominated_cap (W a b : PTm 2) (Kp : PTm 1) (N d t x v R q A Aw : PTm n)
    (hR : Γ ⊢[PRAAx] le one R) (hK : Γ ⊢[PRAAx] inst1 Kp x ≐ anchorDegree R q)
    (ht : Γ ⊢[PRAAx] le t (pw two q))
    (posW : Γ ⊢[PRAAx] positiveTerms W N x) (posB : Γ ⊢[PRAAx] positiveTerms b N x)
    (turned : Γ ⊢[PRAAx] turnedTerms a b N x v)
    (hv : Γ ⊢[PRAAx] imaginary v) (hU : Γ ⊢[PRAAx] bounded v one two)
    (rowsA : Γ ⊢[PRAAx] summandsBounded a N x R one)
    (caps : Γ ⊢[PRAAx] columnCaps W b N (succ d) x A one)
    (hAw : Γ ⊢[PRAAx] le (num 6*A) Aw) :
    Γ ⊢[PRAAx] diskCap (buffer (verticalWeight W a Kp) (lift a) d N (pairT t x)) (num 3) (num 4)
      Aw one :=
  decay_inner_cap _ d (num 3*A) Aw (buffer_length _ _ d N _)
    (vert_decay_caps W a b Kp N d t x v R q A hR hK ht posW posB turned hv hU rowsA caps)
    (by ipra_le!)

/-! ### The window family -/

/-- **The cap of the chart of the stage `t` of the window along a vertical path, by domination**:
on `|ζ| ≤ 3/4`, every `Aw ≥ 6·A`, with `A` the constant of the table `m_j ≤ A/2^j`, `j ≤ Kp(x)`,
of the moments of the real window `(W, b)`. The demand `qd` is arbitrary. -/
theorem vert_window_dominated_cap (W a b : PTm 2) (Nw Kp : PTm 1) (t qd x v R q A Aw : PTm n)
    (hR : Γ ⊢[PRAAx] le one R) (hK : Γ ⊢[PRAAx] inst1 Kp x ≐ anchorDegree R q)
    (ht : Γ ⊢[PRAAx] le t (pw two q))
    (posW : Γ ⊢[PRAAx] positiveTerms W (inst1 Nw x) x)
    (posB : Γ ⊢[PRAAx] positiveTerms b (inst1 Nw x) x)
    (turned : Γ ⊢[PRAAx] turnedTerms a b (inst1 Nw x) x v)
    (hv : Γ ⊢[PRAAx] imaginary v) (hU : Γ ⊢[PRAAx] bounded v one two)
    (rowsA : Γ ⊢[PRAAx] summandsBounded a (inst1 Nw x) x R one)
    (caps : Γ ⊢[PRAAx] columnCaps W b (inst1 Nw x) (succ (inst1 Kp x)) x A one)
    (hAw : Γ ⊢[PRAAx] le (num 6*A) Aw) :
    Γ ⊢[PRAAx] diskCap (inst3 (vertWindow W a Nw Kp) t qd x) (num 3) (num 4) Aw one := by
  rw [vert_window_at]
  exact vert_buffer_dominated_cap W a b Kp _ _ t x v R q A Aw hR hK ht posW posB turned hv hU
    rowsA caps hAw

/-- The same on the disk `|ζ| ≤ 2`. -/
theorem vert_window_dominated_wide (W a b : PTm 2) (Nw Kp : PTm 1) (t qd x v R q A Aw : PTm n)
    (hR : Γ ⊢[PRAAx] le one R) (hK : Γ ⊢[PRAAx] inst1 Kp x ≐ anchorDegree R q)
    (ht : Γ ⊢[PRAAx] le t (pw two q))
    (posW : Γ ⊢[PRAAx] positiveTerms W (inst1 Nw x) x)
    (posB : Γ ⊢[PRAAx] positiveTerms b (inst1 Nw x) x)
    (turned : Γ ⊢[PRAAx] turnedTerms a b (inst1 Nw x) x v)
    (hv : Γ ⊢[PRAAx] imaginary v) (hU : Γ ⊢[PRAAx] bounded v one two)
    (rowsA : Γ ⊢[PRAAx] summandsBounded a (inst1 Nw x) x R one)
    (caps : Γ ⊢[PRAAx] columnCaps W b (inst1 Nw x) (succ (inst1 Kp x)) x A one)
    (hAw : Γ ⊢[PRAAx] le (num 6*A) Aw) :
    Γ ⊢[PRAAx] diskCap (inst3 (vertWindow W a Nw Kp) t qd x) two one Aw one := by
  rw [vert_window_at]
  exact vert_buffer_dominated_wide W a b Kp _ _ t x v R q A Aw hR hK ht posW posB turned hv hU
    rowsA caps hAw

/-- **The cap by domination for the argument program `turnedArgument u b`**: the direction is
`u(x)`, purely imaginary with `|u(x)| ≤ 1/2`. -/
theorem turned_window_dominated_cap (W b : PTm 2) (u Nw Kp : PTm 1) (t qd x R q A Aw : PTm n)
    (hR : Γ ⊢[PRAAx] le one R) (hK : Γ ⊢[PRAAx] inst1 Kp x ≐ anchorDegree R q)
    (ht : Γ ⊢[PRAAx] le t (pw two q))
    (posW : Γ ⊢[PRAAx] positiveTerms W (inst1 Nw x) x)
    (posB : Γ ⊢[PRAAx] positiveTerms b (inst1 Nw x) x)
    (hv : Γ ⊢[PRAAx] imaginary (inst1 u x)) (hU : Γ ⊢[PRAAx] bounded (inst1 u x) one two)
    (rowsA : Γ ⊢[PRAAx] summandsBounded (turnedArgument u b) (inst1 Nw x) x R one)
    (caps : Γ ⊢[PRAAx] columnCaps W b (inst1 Nw x) (succ (inst1 Kp x)) x A one)
    (hAw : Γ ⊢[PRAAx] le (num 6*A) Aw) :
    Γ ⊢[PRAAx] diskCap (inst3 (vertWindow W (turnedArgument u b) Nw Kp) t qd x) (num 3) (num 4)
      Aw one :=
  vert_window_dominated_cap W (turnedArgument u b) b Nw Kp t qd x (inst1 u x) R q A Aw hR hK ht
    posW posB (turned_argument_terms u b _ x) hv hU rowsA caps hAw

/-! ### The table of the real moments from other forms of a cap of the real window -/

/-- A table up to `J` is a table up to every `J' ≤ J`. -/
theorem column_caps_restrict (W b : PTm 2) (N J J' x A s : PTm n) (hJ : Γ ⊢[PRAAx] le J' J)
    (caps : Γ ⊢[PRAAx] columnCaps W b N J x A s) : Γ ⊢[PRAAx] columnCaps W b N J' x A s := by
  unfold columnCaps
  ipra_enter [hj] with [hJ, caps] using [subst_columnCaps]
  exact caps_at W b _ _ _ _ _ (var 0) caps (lt_of_lt_of_le hj hJ)

/-- The table from the quarter caps `|c_j| ≤ (B+1)/4^j` of the real chart of degree `d`
(`WideTransformCap.positive_quarter_caps`), with `A = B+1`. -/
theorem column_caps_of_quarter (W b : PTm 2) (N d x B : PTm n)
    (caps : Γ ⊢[PRAAx] quarterCaps (buffer W b d N x) d B) :
    Γ ⊢[PRAAx] columnCaps W b N (succ d) x (B+one) one := by
  unfold columnCaps
  ipra_enter [hj] with [caps] using [subst_quarterCaps, subst_buffer]
  exact bound_congr (coefficient_at W b _ _ _ (var 0) hj) (.eqRefl _) (.eqRefl _)
    (bounded_radius_mono _ _ _ _ _ (unit_positive _) (unit_positive _)
      (mul_le_mul_left _ (pw_le_pw_exp Common.one_le_two (by ipra_le!)))
      (quarter_at _ _ _ (var 0) caps hj))

/-- The table from a cap `B` of the real chart of degree `d` on a disk of radius `ρ ≥ 2`, by the
Cauchy estimate, with `A = B`. -/
theorem column_caps_of_disk (W b : PTm 2) (N d x ρ B : PTm n) (hρ : Γ ⊢[PRAAx] le two ρ)
    (cap : Γ ⊢[PRAAx] diskCap (buffer W b d N x) ρ one B one) :
    Γ ⊢[PRAAx] columnCaps W b N (succ d) x B one := by
  have circle := disk_circle _ two B (disk_cap_mono _ ρ two B hρ cap)
  unfold columnCaps
  ipra_enter [hj] with [circle] using [subst_evaluatedCircle, subst_radiusPoint, subst_buffer]
  have hcoef := coefficient_at W b (Syn.shift d) (Syn.shift N) (Syn.shift x) (var 0) hj
  exact bound_congr hcoef
    ((congrMul (LeanProofs.IPRA.AnalyticNumberTheory.Order.pw_one_base _) (.eqRefl _)).eqTrans
      (one_mul _))
    ((Common.mul_one_right _).eqTrans (congrAp2 powF (one_mul _).eqSymm (.eqRefl two)))
    (coefficient_bound _ _ (var 0) two one _ one
      (buffer_length W b (Syn.shift d) (Syn.shift N) (Syn.shift x)) hj
      (canonical_congr hcoef (sum_canonical _ _ _)) Common.one_le_two (le_refl one) (le_refl one)
      circle)

#print axioms decay_disk_cap
#print axioms decay_inner_cap
#print axioms vert_decay_caps
#print axioms vert_buffer_dominated_wide
#print axioms vert_buffer_dominated_cap
#print axioms vert_window_dominated_cap
#print axioms vert_window_dominated_wide
#print axioms turned_window_dominated_cap
#print axioms column_caps_restrict
#print axioms column_caps_of_quarter
#print axioms column_caps_of_disk

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.VerticalCapDisk
