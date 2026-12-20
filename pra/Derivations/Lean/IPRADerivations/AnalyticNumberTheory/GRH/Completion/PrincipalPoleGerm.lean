import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderChartDerivativeTransport
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.LogDerivGermDisk
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PrincipalPoleChart
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.ValuePathCap

/-!
# The germ of the pole-free principal function at `s = 1`

Notation of `PrincipalPoleChart`: `G(s) = (s - 1)·L(s, χ₀)` is stored as the table
`P = source q J K` in the evaluator chart of `J`, `c` is the coordinate of `s = 1`, and the chart
table `Q = poleTable q J K` reads `Q(w) = P(c + w/4)`, i.e. `w` sits at `s = 1 + w/4`. At the
report stages `K = reportStage q J u` the chart table has

* the cap `|Q| ≤ M` on `|w| ≤ 2`, `M = normCap q J` (`PrincipalPoleChart.pole_table_cap`),
* the margin `|Q(0)| = |G(1)| ≥ 1/D`, `D = poleDenominator q = 8q` (`pole_table_margin`).

These are exactly the inputs of `LogDerivGermDisk.log_deriv_germ` with `L = 1`; the room
`16·M·D ≤ E` and the precision `M·(2D)·2^k ≤ 2^(K'+1)` are met by the explicit choices

  `E = poleRoom q J = 16·M·D`,   `K' = germOrder q J k = binaryLength (M·(2D)) + k`.

Proved here, for every `q ≥ 1`, chart `J`, report index `u` and precision `k`, with no further
hypothesis:

* `principal_pole_germ`: the germ `principalGerm q J u k = logGerm Q d K'` (`d = horizon q J K`)
  has length `germDegree d K' + 1`, canonical coefficients, approximates the logarithmic derivative
  `Q'/Q` within `2^-k` at every canonical point of the disk `|w| ≤ 1/E`
  (`germApproximation … 1 E k`), and is capped by `1 + 2·M·D` there (`diskCap … 1 E (1+M(2D)) 1`);
  this is the germ format of `LogDerivGermDisk` / `ChartDictionary*`.
* `pole_log_derivative`: the chart rule `P'/P(c + w/4) = 4·(Q'/Q)(w)` for canonical `w`
  (translation and dilation of the Horner derivative).
* `principal_germ_at`: hence, for canonical `w` with `|w| ≤ 1/E`,

    `|P'/P(c + w/4) - 4·principalGerm(w)| ≤ 4/2^k`.

In the analytic model `P'/P = G'/G = L'/L(s, χ₀) + 1/(s - 1)`, so `-4·principalGerm(4(s-1))` is a
germ about `s = 1` of the pole-free principal function `-L'/L(s, χ₀) - 1/(s - 1)` on the disk
`|s - 1| ≤ 1/(4E)`, with the cap `4·(1 + 2MD)`. The pole of the principal column is not in the
germ: the germ is the logarithmic derivative of the zero-free table of `(s - 1)L(s, χ₀)`.

Not proved here: nothing beyond `1 ≤ q` (and canonicity, membership of the disk at the points
where a pointwise statement is read). The radius `1/(4E)` is explicit but small
(`E = 128·q·normCap q J`); it is the radius allowed by the centre margin `1/(8q)` against the
coarse cap `normCap q J`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalPoleGerm

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded)
open GaussianExponentialReference (unit_monotone)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalHorner (canonical evaluate positive_product qadd qmul)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalQuotientPerturbation (quotient subst_quotient)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRationalTranslation (translated translated_length translation_evaluation)
open GaussianRootSchedule (binaryLength binary_length_correct)
open FinitePolePilotChain (diskCap)
open PrimeRemainderLaplaceCauchyDiskCaps (canonicalCoefficients)
open PrimeRemainderChartDerivativeTransport (translated_derivative)
open LogDerivGermPoint (germDegree logGerm)
open LogDerivGermDisk (germApproximation approximation_at log_deriv_germ)
open LargeValueChain (logDeriv)
open PrimeRemainderPrincipalLogDerivative (reportStage)
open PrimeRemainderPrincipalRealLogDerivative (poleDenominator)
open PrincipalRightUniformDerivative (normCap)
open PrincipalTaylorSplit (source source_length)
open QuadraticTaylorSplit (horizon)
open PrincipalPoleChart (poleCentre poleScale poleTable four_positive eight_positive pole_table_length
  pole_table_degree pole_table_cap pole_table_margin)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### The parameters -/

/-- The room `E = 16·M·D` of the germ disk `|w| ≤ 1/E`. -/
def poleRoom (q J : PTm n) : PTm n := num 16*(normCap q J*poleDenominator q)
/-- The number of geometric terms: `binaryLength (M·(2D)) + k`. -/
def germOrder (q J k : PTm n) : PTm n := binaryLength (normCap q J*(two*poleDenominator q))+k
/-- The cap `1 + M·(2D)` of the germ. -/
def germCap (q J : PTm n) : PTm n := one+normCap q J*(two*poleDenominator q)
/-- The germ about `s = 1` of the logarithmic derivative of the pole-corrected principal table, at
the report stage `reportStage q J u`, to the precision `2^-k`. -/
def principalGerm (q J u k : PTm n) : PTm n :=
  logGerm (poleTable q J (reportStage q J u)) (horizon q J (reportStage q J u)) (germOrder q J k)

theorem norm_cap_positive (q J : PTm n) : Γ ⊢[PRAAx] le one (normCap q J) :=
  positive_product _ _ (le_trans (Common.one_le_succ (num 4)) (le_add_right _ _)) (Common.one_le_succ _)

theorem pole_denominator_positive (q : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] le one (poleDenominator q) :=
  positive_product _ _ eight_positive hq

theorem room_two (q J : PTm n) (hq : Γ ⊢[PRAAx] le one q) : Γ ⊢[PRAAx] le two (poleRoom q J) := by
  unfold poleRoom; ipra_le! with [positive_product _ _ (norm_cap_positive q J) (pole_denominator_positive q hq)]

/-- `M·(2D)·2^k ≤ 2^(germOrder + 1)`. -/
theorem germ_precision (q J k : PTm n) :
    Γ ⊢[PRAAx] le (normCap q J*(two*poleDenominator q)*unit k) (unit (succ (germOrder q J k))) :=
  le_trans (le_congr (.eqRefl _) (pw_add two _ k).eqSymm
      (mul_le_mul_right (unit k) (binary_length_correct (normCap q J*(two*poleDenominator q))).andE₁))
    (unit_monotone (le_succ_self _))

/-! ### The germ -/

/-- **The germ of the pole-free principal function at `s = 1`.** -/
theorem principal_pole_germ (q J u k : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    let K := reportStage q J u
    let G := principalGerm q J u k
    let d := horizon q J K
    let K' := germOrder q J k
    Γ ⊢[PRAAx] (length G ≐ succ (germDegree d K')) ⋏
      canonicalCoefficients G (germDegree d K') (succ (germDegree d K')) ⋏
      germApproximation G (poleTable q J K) one (poleRoom q J) k ⋏
      diskCap G one (poleRoom q J) (germCap q J) one :=
  log_deriv_germ _ _ _ one (poleRoom q J) (normCap q J) (poleDenominator q) k
    (pole_table_length q J _) (pole_table_degree q J _) (le_refl one) (pole_denominator_positive q hq)
    (room_two q J hq) (pole_table_cap q J _ hq) (pole_table_margin q J u hq) (le_refl _)
    (germ_precision q J k)

/-! ### The chart rule for the logarithmic derivative -/

/-- `P'/P(c + v) = T'/T(v)` for the translated table `T = P(c + ·)`. -/
theorem translated_log_derivative (P d c v : PTm n) (hP : Γ ⊢[PRAAx] length P ≐ succ d)
    (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] logDeriv (translated P d c) v ≐ logDeriv P (qadd c v) := by
  unfold LargeValueChain.logDeriv
  ipra_congr (quotient (var 0) (var 1) : PTm 2) with
    [translated_derivative P d c v hP hd, translation_evaluation P d c v hP]

/-- **The chart rule.** `P'/P(c + w/4) = 4·(Q'/Q)(w)` for canonical `w`. -/
theorem pole_log_derivative (q J k w : PTm n) (hw : Γ ⊢[PRAAx] canonical w) :
    Γ ⊢[PRAAx] logDeriv (source q J k) (qadd (poleCentre J) (qmul poleScale w)) ≐
      qmul (radiusPoint (num 4) one) (logDeriv (poleTable q J k) w) :=
  (translated_log_derivative (source q J k) (horizon q J k) (poleCentre J) (qmul poleScale w)
      (source_length q J k) (pole_table_degree q J k)).eqSymm.eqTrans
    (ValuePathCap.logDeriv_dilation (translated (source q J k) (horizon q J k) (poleCentre J))
      (horizon q J k) one (num 4) w (translated_length _ _ _) (le_refl one) four_positive hw)

/-- **The germ read in the evaluator chart.** For canonical `w` with `|w| ≤ 1/E`,
`|P'/P(c + w/4) - 4·principalGerm(w)| ≤ 4/2^k`. -/
theorem principal_germ_at (q J u k w : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hw : Γ ⊢[PRAAx] canonical w) (hwE : Γ ⊢[PRAAx] bounded w one (poleRoom q J)) :
    Γ ⊢[PRAAx] distanceBounded
      (logDeriv (source q J (reportStage q J u)) (qadd (poleCentre J) (qmul poleScale w)))
      (qmul (radiusPoint (num 4) one) (evaluate (principalGerm q J u k) w)) (num 4*one) (unit k) :=
  distance_congr (pole_log_derivative q J (reportStage q J u) w hw).eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _)
    (distance_mul_left_one (unit_positive k) (radius_bounded (num 4) one (le_refl one))
      (approximation_at _ _ _ _ _ w (principal_pole_germ q J u k hq).andE₂.andE₂.andE₁ hw hwE))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalPoleGerm
