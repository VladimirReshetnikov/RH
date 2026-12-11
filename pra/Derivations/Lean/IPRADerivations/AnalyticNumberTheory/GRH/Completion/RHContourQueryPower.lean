import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourQueryValue
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourVertexPower
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourMellinNamed
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourLaplaceSeed

/-! Transfer the fixed window polynomial to the explicit Mellin
report at a bound vertex, including its share of the seed accuracy. -/

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourQueryPower

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianEulerIntegrandName (coefficient)
open GaussianGammaEulerHeadShift (shifted)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono)
open GaussianRationalFiniteSum (sum_index_congr)
open GaussianRationalHorner (evaluate)
open GaussianRationalMetric (distanceBounded qsub)
open PrimeRemainderDyadicLaplaceQuadrature (Grid nodeDen)
open PrimeRemainderMellinDirichletPrefix (panels)
open QuadraticRightBoxGrid (centeredVertex)
open RHContourEnvelope (size)
open RHContourLaplaceSeed (denominator denominator_positive)
open RHContourMellinDomination (weights)
open RHContourMellinExplicit (report)
open RHContourMellinGrid (ready)
open RHContourMellinWindow (polynomial value)
open RHContourQuery (fixed atPoint base lift argument lifted)
open RHContourQueryValue (evaluate_at weights_at)
open SignedGammaWindowSelection.Grid (scalarAt)
open WeightedContourRH (chartOrigin)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem square (bF : PTm 1) (x a j : PTm n) :
    Γ ⊢[PRAAx] scalarAt (lift bF*lift bF) (atPoint x a j) ≐ scalarAt bF x*scalarAt bF x := by
  have eq := lifted (Γ := Γ) bF x a j
  simp only [scalarAt,PTm.subst_mul]
  exact congrMul eq eq

private theorem power {z z' b b' : PTm n} (hz : Γ ⊢[PRAAx] z ≐ z') (hb : Γ ⊢[PRAAx] b ≐ b') :
    Γ ⊢[PRAAx] coefficient (shifted z b) b ≐ coefficient (shifted z' b') b' := by
  ipra_congr! with [hz,hb]

private theorem resize (g : Grid) (μ : PTm 2) {N N' x p C E K κ f W y : PTm n}
    (eq : Γ ⊢[PRAAx] N ≐ N') (h : Γ ⊢[PRAAx] weights g μ N x p C E K κ f W y) :
    Γ ⊢[PRAAx] weights g μ N' x p C E K κ f W y := by
  ipra_transport h with [eq]

theorem report_at (qF dF bF rF extraF : PTm 1) (μ : PTm 2)
    (x a j J H T d L m p C E K κ f W y t : PTm n) :
    let g := fixed qF dF bF rF extraF
    let z := atPoint x a j
    let b := scalarAt bF x
    let v := centeredVertex J b one a j
    let N₀ := panels g T (base x)
    let N := panels g T z
    let D := num 4*denominator J H f (succ t)
    (Γ ⊢[PRAAx] le one b) → (Γ ⊢[PRAAx] le a (num 3*b)) → (Γ ⊢[PRAAx] le j (two*b)) →
    (Γ ⊢[PRAAx] ready g N z d (size J H) L m) →
    (Γ ⊢[PRAAx] le m (scalarAt g.logClock z)) →
    (Γ ⊢[PRAAx] weights g μ N₀ (base x) p C E K κ f W y) →
    (Γ ⊢[PRAAx] le (N*(W*num 5)*D) (nodeDen g z*unit m)) →
    (Γ ⊢[PRAAx] distanceBounded
      (evaluate (polynomial g d N₀ (base x) p C E K κ f (chartOrigin J)) v)
      (report g g.logClock (argument bF) (lift bF*lift bF) N z p C E K κ f) one D) := by
  intro g z b v N₀ N D hb ha hj grid clk hw paid
  have fixedArgs := RHContourQuery.shared (Γ := Γ) qF dF bF rF extraF x a j
  have hN : Γ ⊢[PRAAx] N₀ ≐ N := congrMul (.eqRefl _) (RHContourQueryRows.denominator _ _ _ fixedArgs)
  have hw' := resize g μ hN (weights_at g μ _ _ _ _ _ _ _ _ _ _ _ fixedArgs hw)
  have eval := (evaluate_at g (base x) z N₀ d p C E K κ f (chartOrigin J) v fixedArgs).eqTrans
    (sum_index_congr _ hN (.eqRefl _))
  have h := RHContourVertexPower.coefficient_at J H a b j hb ha hj
  have eq := square (Γ := Γ) bF x a j
  have arg := (power (RHContourQuery.argument_at (Γ := Γ) bF x a j) eq).eqTrans h.andE₁
  have main := RHContourMellinNamed.report_distance g g.logClock (argument bF) (lift bF*lift bF) μ
    N z d (size J H) L m p C E K κ f W y (chartOrigin J) v grid
    (le_congr (.eqRefl _) eq.eqSymm (Common.one_le_mul _ _ hb hb)) clk h.andE₂ arg hw'
  have hd : Γ ⊢[PRAAx] le one D :=
    Common.one_le_mul _ _ (by ipra_pos) (denominator_positive J H f (succ t))
  exact distance_congr eval.eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _)
    (distance_radius_mono _ _ _ _ one D (Common.one_le_mul _ _ (unit_positive _) (unit_positive _)) hd
      (le_congr (.eqRefl _) (one_mul _).eqSymm paid) main)

#print axioms square
#print axioms report_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourQueryPower
