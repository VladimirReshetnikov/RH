import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHLevelChangeValue
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHLargeValueMargin
import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Principal.CountedDiskPrincipalBoundaryPhase
import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Principal.CountedDiskPrincipalSplitChart
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianFieldTactics
import IPRADerivations.Foundations.PowerTactics

/-!
# A small value of the principal table passes to the level with one more prime

Notation. `P_q = source q J (reportSplitStage q J L + 1)` is the stored table of
`G_q(s) = (s - 1)·L(s, χ₀ mod q)`; `k_q = prescribedStage q J L` is its stage. For a prime `d ∤ q`
write

  `stepError q d J L = cost(qd, J)·2^(k_q) + (4·cost(q, J) + 2)·2^(k_qd)`,
  `stepScale q d J L = 2^(k_qd)·2^(k_q)`,

so that `stepError/stepScale = cost(qd,J)/2^(k_qd) + (4·cost(q,J) + 2)/2^(k_q)` is the accuracy of
`RHLevelChangeValue.value_prime_step`.

* `source_prime_step`: the relation of `value_prime_step` for the values of the two tables,

      `|P_{qd}(z) - (P_q(z) - U·P_q(z))| ≤ stepError/stepScale`,

  at `z = centeredQuery J a b u v den` with `Re s ≥ 1/2`.
* `small_prime_step`: since `|1 - U| ≤ 4` (`PrincipalPrimeFactorTable.factor_bound`),

      `|P_q(z)| ≤ N/D`  gives  `|P_{qd}(z)| ≤ stepError/stepScale + 4N/D`.

* `node_guards`: a chart point `z = chartPoint (vertexCenter J S H j) w` of the report scan with
  `1/2 ≤ Re s ≤ 1` satisfies the three bounds on the point that `value_prime_step` requires
  (`|z| ≤ A_J - 1/4` because `z` is within `1/2` of its margin point, whose norm is at most
  `A_J - 1 + 1/40`).
* `node_small_step`: `small_prime_step` at such a chart point, in the coordinates of the node.

So a failed source floor `|P_1(z)| < 3/2^(μ+2)` at a node of the remaining region gives a small
value of the table of every level `d`, `d·d'`, … reached by adjoining primes, up to the accuracies
of the tables on the way.

Not proved here: nothing is assumed beyond the displayed hypotheses. Only an upper bound passes
to the higher level: no lower bound for `|1 - U|` (the sampled Euler factor) is derived, so a
lower bound for `|P_q|` does not pass.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHLevelChangeSmall

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open CountedDiskPrincipalBoundaryCoordinates (chart_readback coordinate_bound imaginaryNegative
  imaginaryPositive realNumerator)
open CountedDiskPrincipalBoundaryGeometry (chart_query_radius)
open CountedDiskPrincipalBoundaryPhase (chart_phase_bound)
open CountedDiskPrincipalPhysicalCoordinates (chart_height)
open CountedDiskPrincipalSplitChart (reportSplitStage source_value)
open CountedDiskPrincipalTaylorChart (vertexCenter)
open CountedDiskRetainedTaylorChart (chartPoint)
open GaussianCoefficientNameBounds (bounded_radius_mono bounded_radius_mono_one unit unit_positive)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalHorner (evaluate positive_product qmul)
open GaussianRationalL1 (rawDen)
open GaussianRationalMetric (bounded distanceBounded qsub)
open GaussianRationalReciprocal (bound_congr bounded_product_one_left qone)
open GaussianRationalSyntheticDivision (qmul_congr qsub_congr)
open GaussianRationalTranslation (evaluate_congr)
open GaussianReconstructionRoots (norm_from_distance)
open NonprincipalTaylorWideWeight (radiusNumeratorAt)
open PrincipalPrescribedCofinalComparison (cost)
open PrincipalPrimeFactorTable (factor_bound)
open PrincipalRightUnitArithmetic (unitDirichletRow)
open PrincipalTaylorActiveAgreement (quarter_numerator)
open PrincipalTaylorPrescribedBudget (prescribedStage)
open PrincipalTaylorSplit (source)
open QuarticTaylorCoefficientProgram (anchor)
open RawCharacterWeightedPhaseAgreement (coordinate)
open RetainedLocalEvaluatorAgreement (centeredQuery)
open RetainedTaylorWideCutoffTail (reducedAnchor)
open RHLargeValueMargin (marginPoint margin_radius node_half thirty_nine_le)
open RHLevelChangeValue (phaseFloorStep value_prime_step weightFloorStep)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### The accuracy of one step -/

/-- The numerator of the accuracy of one step. -/
def stepError (q d J L : PTm n) : PTm n :=
  cost (q*d) J*unit (prescribedStage q J L)+
    (one+((one+cost q J)+num 3*cost q J))*unit (prescribedStage (q*d) J L)

/-- The denominator of the accuracy of one step. -/
def stepScale (q d J L : PTm n) : PTm n :=
  unit (prescribedStage (q*d) J L)*unit (prescribedStage q J L)

theorem step_scale_positive (q d J L : PTm n) : Γ ⊢[PRAAx] le one (stepScale q d J L) :=
  positive_product _ _ (unit_positive _) (unit_positive _)

/-- `P - U·P = (1 - U)·P`. -/
theorem factor_out (P U : PTm n) : Γ ⊢[PRAAx] qsub P (qmul U P) ≐ qmul (qsub qone U) P := by
  ipra_gauss_eq

/-! ### The step for the values of the stored tables -/

section Point

variable (q d J L a b u v den : PTm n)

/-- **The Euler relation between the values of the two stored tables.** -/
theorem source_prime_step (K p : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hd : Γ ⊢[PRAAx] prime d) (hnew : Γ ⊢[PRAAx] neg (dvd d q))
    (hL : Γ ⊢[PRAAx] le (num 8) L) (hb : Γ ⊢[PRAAx] le one b) (hden : Γ ⊢[PRAAx] le one den)
    (ha : Γ ⊢[PRAAx] le b (two*a))
    (hPhase : Γ ⊢[PRAAx] bounded (ComplexPhase.coefficient u v den) (anchor J) one)
    (hCoord : Γ ⊢[PRAAx] bounded (coordinate a b u v den) (anchor J) one)
    (hz : Γ ⊢[PRAAx] bounded (centeredQuery J a b u v den)
      (radiusNumeratorAt 3 (succ (succ (reducedAnchor J)))) (num 4))
    (hp : Γ ⊢[PRAAx] le (phaseFloorStep q d J L a b u v den) p)
    (hK : Γ ⊢[PRAAx] le (weightFloorStep q d J L p a b u v den) K) :
    Γ ⊢[PRAAx] distanceBounded
      (evaluate (source (q*d) J (succ (reportSplitStage (q*d) J L))) (centeredQuery J a b u v den))
      (qsub (evaluate (source q J (succ (reportSplitStage q J L))) (centeredQuery J a b u v den))
        (qmul (unitDirichletRow q K p d a b u v den)
          (evaluate (source q J (succ (reportSplitStage q J L))) (centeredQuery J a b u v den))))
      (stepError q d J L) (stepScale q d J L) := by
  have step := value_prime_step q d J L K p a b u v den hq hd hnew hL hb hden ha hPhase hCoord hz
    hp hK
  have e' := source_value (Γ := Γ) (q*d) J L (centeredQuery J a b u v den)
  have e := source_value (Γ := Γ) q J L (centeredQuery J a b u v den)
  exact distance_congr e'.eqSymm (qsub_congr e.eqSymm (qmul_congr (.eqRefl _) e.eqSymm))
    (.eqRefl _) (.eqRefl _) step

/-- **A small value passes to the level `q·d`.** -/
theorem small_prime_step (N D : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hd : Γ ⊢[PRAAx] prime d) (hnew : Γ ⊢[PRAAx] neg (dvd d q))
    (hL : Γ ⊢[PRAAx] le (num 8) L) (hb : Γ ⊢[PRAAx] le one b) (hden : Γ ⊢[PRAAx] le one den)
    (ha : Γ ⊢[PRAAx] le b (two*a))
    (hPhase : Γ ⊢[PRAAx] bounded (ComplexPhase.coefficient u v den) (anchor J) one)
    (hCoord : Γ ⊢[PRAAx] bounded (coordinate a b u v den) (anchor J) one)
    (hz : Γ ⊢[PRAAx] bounded (centeredQuery J a b u v den)
      (radiusNumeratorAt 3 (succ (succ (reducedAnchor J)))) (num 4))
    (hD : Γ ⊢[PRAAx] le one D)
    (small : Γ ⊢[PRAAx] bounded
      (evaluate (source q J (succ (reportSplitStage q J L))) (centeredQuery J a b u v den)) N D) :
    Γ ⊢[PRAAx] bounded
      (evaluate (source (q*d) J (succ (reportSplitStage (q*d) J L))) (centeredQuery J a b u v den))
      (stepError q d J L*D+(num 4*N)*stepScale q d J L) (stepScale q d J L*D) := by
  let p := phaseFloorStep q d J L a b u v den
  let K := weightFloorStep q d J L p a b u v den
  let U := unitDirichletRow q K p d a b u v den
  let P := evaluate (source q J (succ (reportSplitStage q J L))) (centeredQuery J a b u v den)
  have hd1 : Γ ⊢[PRAAx] le one d := le_trans Common.one_le_two hd.andE₁
  have step := source_prime_step q d J L a b u v den K p hq hd hnew hL hb hden ha hPhase hCoord hz
    (le_refl _) (le_refl _)
  have fb := factor_bound q K p a b u v den d hd1 hden
  have tgt : Γ ⊢[PRAAx] bounded (qsub P (qmul U P)) (num 4*N) D :=
    bound_congr (factor_out P U).eqSymm (.eqRefl _) (.eqRefl _)
      (bounded_product_one_left hD fb small)
  exact norm_from_distance _ _ _ _ _ _ (step_scale_positive q d J L) hD step tgt

end Point

/-! ### The nodes of the report scan -/

/-- `H + 4 ≤ A_J` for `H ≤ J + 8`. -/
theorem height_le_anchor (J H : PTm n) (hH : Γ ⊢[PRAAx] le H (J+num 8)) :
    Γ ⊢[PRAAx] le (H+num 4) (anchor J) := by
  let x := J+num 12
  have hx : Γ ⊢[PRAAx] le one x := le_trans (Common.one_le_succ _) (le_add_left (num 12) J)
  have sq := le_congr (one_mul x) (.eqRefl _) (mul_le_mul_right x hx)
  have twice : Γ ⊢[PRAAx] le (H+num 4) (two*x) := by
    dsimp only [x]
    ipra_le sl hH + sl (zero_le J) + 12
  have grow : Γ ⊢[PRAAx] le (two*(x*x)) (num 1024*(x*x)) :=
    mul_le_mul_right (x*x) (le_of_eq_add (d := num 1022) (by ipra_ring))
  exact le_trans twice (le_trans (mul_le_mul_left two sq)
    (le_congr (.eqRefl _) (QuarticTaylorBudgets.anchor_eq_square J).eqSymm grow))

/-- `(1/2) + (A - 39/40) ≤ A - 1/4`. -/
theorem quarter_fit (J : PTm n) :
    Γ ⊢[PRAAx] le ((one*num 40+monus (num 40*anchor J) (num 39)*two)*num 4)
      (monus (num 4*anchor J) one*(two*num 40)) := by
  have h4 : Γ ⊢[PRAAx] le one (num 4*anchor J) :=
    Common.one_le_mul _ _ (Common.one_le_succ (num 3)) (QuarticTaylorBudgets.anchor_positive J)
  ipra_le! with [eq_add_of_le (thirty_nine_le (Γ := Γ) J), eq_add_of_le h4]

section Node

variable (J S H j w : PTm n)

/-- **The bounds on a node with `1/2 ≤ Re s ≤ 1`** that the comparison with the corrected
prefixes requires, in the coordinates read from the node. -/
theorem node_guards (hS : Γ ⊢[PRAAx] le one S) (hH : Γ ⊢[PRAAx] le H (J+num 8))
    (hj : Γ ⊢[PRAAx] le j (two*(H*S))) (hw : Γ ⊢[PRAAx] bounded w one one)
    (hhalf : Γ ⊢[PRAAx] le (rawDen (chartPoint (vertexCenter J S H j) w))
      (two*realNumerator (anchor J) (chartPoint (vertexCenter J S H j) w)))
    (hab : Γ ⊢[PRAAx] le (realNumerator (anchor J) (chartPoint (vertexCenter J S H j) w))
      (rawDen (chartPoint (vertexCenter J S H j) w))) :
    let z := chartPoint (vertexCenter J S H j) w
    let E := rawDen z
    let a := realNumerator (anchor J) z
    let tp := imaginaryPositive z
    let tn := imaginaryNegative z
    Γ ⊢[PRAAx] bounded (ComplexPhase.coefficient tp tn E) (anchor J) one ⋏
      (bounded (coordinate a E tp tn E) (anchor J) one ⋏
        bounded (centeredQuery J a E tp tn E)
          (radiusNumeratorAt 3 (succ (succ (reducedAnchor J)))) (num 4)) := by
  intro z E a tp tn
  have hA := height_le_anchor J H hH
  have read := chart_readback J S H j w hS hH hj hw
  have phase := bounded_radius_mono_one hA (chart_phase_bound J S H j w hS hH hj hw)
  have coord := bounded_radius_mono_one hA (coordinate_bound J S H j w hS hH hj hw)
  have hz16 := chart_query_radius J S H j w hS hH hj hw
  have box := chart_height J S H j w hS hH hj hw
  have half := node_half J H z hz16 box hhalf hab
  have mr := margin_radius J H z hH box
  have h40 : Γ ⊢[PRAAx] le one (num 40) := Common.one_le_succ (num 39)
  have h4 : Γ ⊢[PRAAx] le one (num 4) := Common.one_le_succ (num 3)
  have nz := norm_from_distance z (marginPoint J H z) one two _ (num 40) Common.one_le_two h40
    half mr
  have quarter : Γ ⊢[PRAAx] bounded z (monus (num 4*anchor J) one) (num 4) :=
    bounded_radius_mono z _ _ _ _ (positive_product _ _ Common.one_le_two h40) h4
      (quarter_fit J) nz
  exact .andI phase (.andI coord
    (bound_congr read.andE₂.andE₂.eqSymm (quarter_numerator J) (.eqRefl _) quarter))

/-- **A small value at a node passes to the level `q·d`.** -/
theorem node_small_step (q d L N D : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hd : Γ ⊢[PRAAx] prime d) (hnew : Γ ⊢[PRAAx] neg (dvd d q))
    (hL : Γ ⊢[PRAAx] le (num 8) L)
    (hS : Γ ⊢[PRAAx] le one S) (hH : Γ ⊢[PRAAx] le H (J+num 8))
    (hj : Γ ⊢[PRAAx] le j (two*(H*S))) (hw : Γ ⊢[PRAAx] bounded w one one)
    (hhalf : Γ ⊢[PRAAx] le (rawDen (chartPoint (vertexCenter J S H j) w))
      (two*realNumerator (anchor J) (chartPoint (vertexCenter J S H j) w)))
    (hab : Γ ⊢[PRAAx] le (realNumerator (anchor J) (chartPoint (vertexCenter J S H j) w))
      (rawDen (chartPoint (vertexCenter J S H j) w)))
    (hD : Γ ⊢[PRAAx] le one D)
    (small : Γ ⊢[PRAAx] bounded (evaluate (source q J (succ (reportSplitStage q J L)))
      (chartPoint (vertexCenter J S H j) w)) N D) :
    Γ ⊢[PRAAx] bounded (evaluate (source (q*d) J (succ (reportSplitStage (q*d) J L)))
      (chartPoint (vertexCenter J S H j) w))
      (stepError q d J L*D+(num 4*N)*stepScale q d J L) (stepScale q d J L*D) := by
  let z := chartPoint (vertexCenter J S H j) w
  let E := rawDen z
  let a := realNumerator (anchor J) z
  let tp := imaginaryPositive z
  let tn := imaginaryNegative z
  have read := chart_readback J S H j w hS hH hj hw
  have g := node_guards J S H j w hS hH hj hw hhalf hab
  have query : Γ ⊢[PRAAx] centeredQuery J a E tp tn E ≐ z := read.andE₂.andE₂
  have small' := bound_congr (evaluate_congr (.eqRefl _) query.eqSymm) (.eqRefl _) (.eqRefl _) small
  have res := small_prime_step q d J L a E tp tn E N D hq hd hnew hL read.andE₁ read.andE₁ hhalf
    g.andE₁ g.andE₂.andE₁ g.andE₂.andE₂ hD small'
  exact bound_congr (evaluate_congr (.eqRefl _) query) (.eqRefl _) (.eqRefl _) res

end Node

#print axioms source_prime_step
#print axioms node_guards
#print axioms node_small_step

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHLevelChangeSmall
