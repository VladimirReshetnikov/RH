import IPRADerivations.AnalyticNumberTheory.GRH.Completion.StageClosenessLater

/-!
# The stored principal tables of two stages are close

Notation. `q J k k′ s s′ a b u v den` are arbitrary terms, `A = anchor J = 1024·(J+12)²`,
`T_k = PrincipalTaylorSplit.source q J k` is the stored Taylor table of the principal function of
the level `q` at the stage `k` (for `q = 1` the table of `(s − 1)·ζ(s)` in the chart with the
centre `A`), `z = centeredQuery J a b u v den` is the chart point of `σ + iτ` with `σ = a/b`,
`τ = (u − v)/den`, and `E = StageClosenessLater.stageCost q J`, a term in `q` and `J` only.

## The common object

The two tables are compared through ONE corrected Dirichlet prefix

    `R = rawCorrected (q·4^(t + t′)) q K p a b u v den A z`,

`t = 5·(s + binaryLength (termCountFor q J k))` and `t′` the same exponent of the stage `k′`, at a
phase precision `p` and a root clock `K` above the floors of both stages. The prefix does not
mention a stage. `StageClosenessLater.stage_against_later` gives `|R − T_k(z)| ≤ E/2^s` and
`|R − T_{k′}(z)| ≤ E/2^(s′)`.

## Results

* `offset_lower`: `binaryLength A ≤ w`, `binaryLength q ≤ w` and `19 ≤ w` for `w = offset q J`.
* `stage_guards`: the window guards of EVERY stage `k` at the precision `s = k`, for `q ≥ 1`
  (`WindowGuards Γ q J k k (5·(k + binaryLength (termCountFor q J k))) 9`). No clock is needed:
  the payment `51k + 5·binaryLength q + 50·binaryLength (termCountFor q J k) + 2 ≤ 128·(k + w)`
  holds for all `k`.
* `two_stages`: for precisions `s ≤ 2k + 1`, `s′ ≤ 2k′ + 1` whose window guards hold,

      `|T_k(z) − T_{k′}(z)| ≤ E/2^s + E/2^(s′)`

  (numerator `E·2^(s′) + E·2^s`, denominator `2^s·2^(s′)`).
* `stage_closeness` (**two arbitrary stages**): for `q ≥ 1` and ALL `k`, `k′`,

      `|T_k(z) − T_{k′}(z)| ≤ E/2^k + E/2^(k′)`.

* `stage_closeness_le` (**the plain two-stage form**): for `k ≤ k′`,
  `|T_k(z) − T_{k′}(z)| ≤ 2E/2^k`: the accuracy of the coarser stage.

The domain of all three: `z = centeredQuery J a b u v den` with `b, den ≥ 1`, `σ ≥ 1/2`
(`b ≤ 2a`), `|τ| ≤ A` (`hPhase`), `|σ + iτ| ≤ A` (`hCoord`) and `|z| ≤ A − 1/4` (`hz`). These are
the hypotheses on the point of `PrincipalPrescribedCofinalComparison.against_prescribed_half`.
`StageClosenessNode` derives them at the nodes of the report scan with `1/2 ≤ Re s ≤ 1`.

Not proved here: closeness on a disk for a general Gaussian rational `z` (the corrected prefix is
a function of the coordinates `a b u v den`, so the point must be a centred query); closeness for
`σ < 1/2` (the comparison of the prefixes of two lengths,
`PrincipalRegularizedCofinalTail.cofinal_at_later`, requires `b ≤ 2a`); and any comparison of the
tables at two different points.
-/

set_option autoImplicit false
set_option maxHeartbeats 750000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.StageCloseness

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianExponentialReference (unit_monotone)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_symmetric)
open GaussianRationalHorner (evaluate)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRootSchedule (binaryLength binary_length_correct binary_length_minimal)
open PrincipalTaylorSharedObservation (rawCorrected)
open PrincipalRegularizedCofinalTail (subst_rawCorrected)
open PrincipalTaylorPrescribedBudget (offset suffixPrecision WindowGuards window_guards)
open PrincipalTaylorSplit (source)
open RawCharacterWeightedPhaseAgreement (coordinate)
open RetainedLocalEvaluatorAgreement (centeredQuery)
open QuarticTaylorCoefficientProgram (anchor)
open QuarticTaylorBudgets (termCountFor strictBinaryLength anchor_positive)
open NonprincipalTaylorWideWeight (radiusNumeratorAt)
open RetainedTaylorWideCutoffTail (reducedAnchor)
open StageClosenessLater (shell length phaseFloor weightFloor stageCost term_count_shape
  stage_against_later)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (IPRA.Q.mk Γ t)

/-! ### Bits -/

private theorem product {x y a b : PTm n} (hx : Γ ⊢[PRAAx] le x (unit a))
    (hy : Γ ⊢[PRAAx] le y (unit b)) : Γ ⊢[PRAAx] le (x*y) (unit (a+b)) :=
  le_congr (.eqRefl _) (pw_add two a b).eqSymm
    (LeanProofs.IPRA.AnalyticNumberTheory.PhiLower.le_mul_mono hx hy)

private theorem length_paid {x b : PTm n} (h : Γ ⊢[PRAAx] le x (unit b)) :
    Γ ⊢[PRAAx] le (binaryLength x) b :=
  (lt_or_le b (binaryLength x)).orE
    (.botE _ (.impE (binary_length_minimal x b Prf.hyp0) h.wk)) Prf.hyp0

private theorem strict_bound (x : PTm n) : Γ ⊢[PRAAx] le x (unit (strictBinaryLength x)) :=
  le_trans (le_trans (Common.le_add_monus x one) (add_le_add_right _ Common.one_le_two))
    (binary_length_correct _).andE₁

private theorem le_mul_left {U V : PTm n} (hU : Γ ⊢[PRAAx] le one U) : Γ ⊢[PRAAx] le V (U*V) :=
  le_congr (one_mul V) (.eqRefl _) (mul_le_mul_right V hU)

private theorem le_mul_right {U V : PTm n} (hU : Γ ⊢[PRAAx] le one U) : Γ ⊢[PRAAx] le V (V*U) :=
  le_congr (Common.mul_one_right V) (.eqRefl _) (mul_le_mul_left V hU)

/-- **The offset of the degree is at least the bit lengths of the anchor and of the level, and at
least `19`.** -/
theorem offset_lower (q J : PTm n) :
    Γ ⊢[PRAAx] le (binaryLength (anchor J)) (offset q J) ⋏
      (le (binaryLength q) (offset q J) ⋏ le (num 19) (offset q J)) := by
  let A := anchor J
  let P : PTm n := pw two (num 11)
  let S : PTm n := pw (succ A) two
  let M := P*succ q*S
  let V := pw two (num 7)*A
  let X := two*M*V
  have hA := anchor_positive (Γ := Γ) J
  have hP : Γ ⊢[PRAAx] le (num 2048) P :=
    le_congr (.eqRefl _) (pw_numeral 2 11).eqSymm (le_refl _)
  have h7 : Γ ⊢[PRAAx] le (num 128) (pw two (num 7)) :=
    le_congr (.eqRefl _) (pw_numeral 2 7).eqSymm (le_refl _)
  have hP1 : Γ ⊢[PRAAx] le one P := le_trans (Common.one_le_succ (num 2047)) hP
  have h71 : Γ ⊢[PRAAx] le one (pw two (num 7)) := le_trans (Common.one_le_succ (num 127)) h7
  have hS : Γ ⊢[PRAAx] le one S := pw_one_le (Common.one_le_succ A) two
  have hM : Γ ⊢[PRAAx] le (num 2048) M :=
    le_congr (by ipra_ring) (.eqRefl _)
      (LeanProofs.IPRA.AnalyticNumberTheory.PhiLower.le_mul_mono
        (LeanProofs.IPRA.AnalyticNumberTheory.PhiLower.le_mul_mono hP (Common.one_le_succ q)) hS)
  have hV : Γ ⊢[PRAAx] le (num 128) V :=
    le_congr (Common.mul_one_right _) (.eqRefl _)
      (LeanProofs.IPRA.AnalyticNumberTheory.PhiLower.le_mul_mono h7 hA)
  have hM1 : Γ ⊢[PRAAx] le one (two*M) :=
    Common.one_le_mul _ _ Common.one_le_two (le_trans (Common.one_le_succ (num 2047)) hM)
  have hV1 : Γ ⊢[PRAAx] le one V := le_trans (Common.one_le_succ (num 127)) hV
  have cap : Γ ⊢[PRAAx] le X (unit (offset q J)) := strict_bound X
  have aX : Γ ⊢[PRAAx] le A X := le_trans (le_mul_left h71) (le_mul_left hM1)
  have qX : Γ ⊢[PRAAx] le q X :=
    le_trans (le_succ_self q) (le_trans (le_mul_left hP1) (le_trans (le_mul_right hS)
      (le_trans (le_mul_left Common.one_le_two) (le_mul_right hV1))))
  have big : Γ ⊢[PRAAx] le (unit (num 19)) X :=
    le_congr ((pw_numeral 2 19).eqTrans (by ipra_ring)).eqSymm (.eqRefl _)
      (LeanProofs.IPRA.AnalyticNumberTheory.PhiLower.le_mul_mono (mul_le_mul_left two hM) hV)
  exact .andI (length_paid (le_trans aX cap)) (.andI (length_paid (le_trans qX cap))
    (LeanProofs.IPRA.Geometry.HypercubeSplit.exp_le_of_pw_le (le_trans big cap)))

/-! ### The guards of every stage at its own precision -/

/-- **The window guards of every stage at the precision `s = k`.** -/
theorem stage_guards (q J k : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    WindowGuards Γ q J k k (shell q J k k) (num 9) := by
  let A := anchor J
  let w := offset q J
  let M := termCountFor q J k
  let t := shell q J k k
  have low := offset_lower (Γ := Γ) q J
  have kw : Γ ⊢[PRAAx] le (k+w) (unit (k+w)) :=
    le_trans (le_succ_self _) (RationalClosure.succ_le_two_pow _)
  have h128 : Γ ⊢[PRAAx] le (num 128) (unit (num 7)) :=
    le_congr (.eqRefl _) (pw_numeral 2 7).eqSymm (le_refl _)
  have cap : Γ ⊢[PRAAx] le M (unit (num 7+(k+w)+binaryLength A)) :=
    le_congr (term_count_shape q J k).eqSymm (.eqRefl _)
      (product (product h128 kw) (binary_length_correct A).andE₁)
  have mbit := length_paid cap
  have pay : Γ ⊢[PRAAx] le (k+num 5*(binaryLength q+two*t)+two) (num 128*(k+w)) := by
    change Γ ⊢[PRAAx] le (k+num 5*(binaryLength q+two*(num 5*(k+binaryLength M)))+two)
      (num 128*(k+w))
    ipra_le 50*sl mbit+50*sl low.andE₁+5*sl low.andE₂.andE₁+23*sl low.andE₂.andE₂+
      27*sl (zero_le k)+85
  have geom : Γ ⊢[PRAAx] le (num 9*suffixPrecision q J k k) (two*t) := by
    change Γ ⊢[PRAAx] le (num 9*suffixPrecision q J k k) (two*(num 5*suffixPrecision q J k k))
    ipra_le sl (zero_le (suffixPrecision q J k k))
  exact window_guards q J k k t (num 9) hq (Common.one_le_succ (num 8)) pay geom

/-! ### Two stages through one corrected prefix -/

section Point

variable (q J : PTm n) (a b u v den : PTm n)

/-- **Two stages at precisions whose guards hold**: `|T_k(z) − T_{k′}(z)| ≤ E/2^s + E/2^(s′)`. -/
theorem two_stages (s s' k k' : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hb : Γ ⊢[PRAAx] le one b) (hd : Γ ⊢[PRAAx] le one den)
    (ha : Γ ⊢[PRAAx] le b (two*a))
    (hPhase : Γ ⊢[PRAAx] bounded (ComplexPhase.coefficient u v den) (anchor J) one)
    (hCoord : Γ ⊢[PRAAx] bounded (coordinate a b u v den) (anchor J) one)
    (hz : Γ ⊢[PRAAx] bounded (centeredQuery J a b u v den)
      (radiusNumeratorAt 3 (succ (succ (reducedAnchor J)))) (num 4))
    (g : WindowGuards Γ q J s k (shell q J s k) (num 9))
    (g' : WindowGuards Γ q J s' k' (shell q J s' k') (num 9))
    (hs : Γ ⊢[PRAAx] le s (succ (two*k))) (hs' : Γ ⊢[PRAAx] le s' (succ (two*k'))) :
    Γ ⊢[PRAAx] distanceBounded (evaluate (source q J k) (centeredQuery J a b u v den))
      (evaluate (source q J k') (centeredQuery J a b u v den))
      (stageCost q J*unit s'+stageCost q J*unit s) (unit s*unit s') := by
  let z := centeredQuery J a b u v den
  let t := shell q J s k
  let t' := shell q J s' k'
  let p := phaseFloor q J s k t' a b u v den+phaseFloor q J s' k' t a b u v den
  let K := weightFloor q J s k p b+weightFloor q J s' k' p b
  have h1 := stage_against_later q J s k t' K p a b u v den hq hb hd ha hPhase hCoord hz g hs
    (le_add_right _ _) (le_add_right _ _)
  have h2 := stage_against_later q J s' k' t K p a b u v den hq hb hd ha hPhase hCoord hz g' hs'
    (le_add_left _ _) (le_add_left _ _)
  have len : Γ ⊢[PRAAx] length q J s k t' ≐ length q J s' k' t :=
    congrMul (.eqRefl q) (congrAp2 powF (congrMul (.eqRefl two) (add_comm t t')) (.eqRefl two))
  have same : Γ ⊢[PRAAx] rawCorrected (length q J s k t') q K p a b u v den (anchor J) z ≐
      rawCorrected (length q J s' k' t) q K p a b u v den (anchor J) z := by
    ipra_congr (rawCorrected (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) (var 8)
      (var 9) (var 10) : PTm 11) with [len,.eqRefl _,.eqRefl _,.eqRefl _,.eqRefl _,.eqRefl _,
        .eqRefl _,.eqRefl _,.eqRefl _,.eqRefl _,.eqRefl _]
      using [subst_rawCorrected]
  exact GaussianReconstructionRoots.distance_triangle _ _ _ _ _ _ _ (unit_positive s)
    (unit_positive s')
    (distance_symmetric _ _ _ _ (unit_positive s)
      (distance_congr same (.eqRefl _) (.eqRefl _) (.eqRefl _) h1)) h2

private theorem own_precision (k : PTm n) : Γ ⊢[PRAAx] le k (succ (two*k)) := by
  ipra_le sl (zero_le k)+1

/-- **The stored principal tables of two arbitrary stages are close**:
`|T_k(z) − T_{k′}(z)| ≤ E/2^k + E/2^(k′)`. -/
theorem stage_closeness (k k' : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hb : Γ ⊢[PRAAx] le one b) (hd : Γ ⊢[PRAAx] le one den)
    (ha : Γ ⊢[PRAAx] le b (two*a))
    (hPhase : Γ ⊢[PRAAx] bounded (ComplexPhase.coefficient u v den) (anchor J) one)
    (hCoord : Γ ⊢[PRAAx] bounded (coordinate a b u v den) (anchor J) one)
    (hz : Γ ⊢[PRAAx] bounded (centeredQuery J a b u v den)
      (radiusNumeratorAt 3 (succ (succ (reducedAnchor J)))) (num 4)) :
    Γ ⊢[PRAAx] distanceBounded (evaluate (source q J k) (centeredQuery J a b u v den))
      (evaluate (source q J k') (centeredQuery J a b u v den))
      (stageCost q J*unit k'+stageCost q J*unit k) (unit k*unit k') :=
  two_stages q J a b u v den k k' k k' hq hb hd ha hPhase hCoord hz (stage_guards q J k hq)
    (stage_guards q J k' hq) (own_precision k) (own_precision k')

/-- `E/2^k + E/2^(k′) ≤ 2E/2^k` for `k ≤ k′`. -/
theorem coarser_radius (E k k' : PTm n) (hk : Γ ⊢[PRAAx] le k k') :
    Γ ⊢[PRAAx] le ((E*unit k'+E*unit k)*unit k) ((two*E)*(unit k*unit k')) := by
  have hU := unit_monotone hk
  ipra_le 𝔞 E * 𝔞 (unit k) * sl hU

/-- **The plain two-stage form**: for `k ≤ k′`, `|T_k(z) − T_{k′}(z)| ≤ 2E/2^k`, the accuracy of
the coarser stage. -/
theorem stage_closeness_le (k k' : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hb : Γ ⊢[PRAAx] le one b) (hd : Γ ⊢[PRAAx] le one den)
    (ha : Γ ⊢[PRAAx] le b (two*a))
    (hPhase : Γ ⊢[PRAAx] bounded (ComplexPhase.coefficient u v den) (anchor J) one)
    (hCoord : Γ ⊢[PRAAx] bounded (coordinate a b u v den) (anchor J) one)
    (hz : Γ ⊢[PRAAx] bounded (centeredQuery J a b u v den)
      (radiusNumeratorAt 3 (succ (succ (reducedAnchor J)))) (num 4))
    (hk : Γ ⊢[PRAAx] le k k') :
    Γ ⊢[PRAAx] distanceBounded (evaluate (source q J k) (centeredQuery J a b u v den))
      (evaluate (source q J k') (centeredQuery J a b u v den)) (two*stageCost q J) (unit k) :=
  distance_radius_mono _ _ _ _ _ _
    (GaussianRationalHorner.positive_product _ _ (unit_positive k) (unit_positive k'))
    (unit_positive k) (coarser_radius (stageCost q J) k k' hk)
    (stage_closeness q J a b u v den k k' hq hb hd ha hPhase hCoord hz)

end Point

#print axioms offset_lower
#print axioms stage_guards
#print axioms two_stages
#print axioms stage_closeness
#print axioms stage_closeness_le

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.StageCloseness
