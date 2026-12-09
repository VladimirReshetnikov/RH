import IPRADerivations.AnalyticNumberTheory.GRH.Completion.NodeCoefficientsPrefix
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderFractionalHarmonicLog
import IPRADerivations.Foundations.PowerTactics

/-!
# The logarithm terms of two remainders at the same node, meshes `m` and `m'`

Notation of `PrimeRemainderFractionalHarmonicLog` and `NodeCoefficientsRounding`: `S(n, F) =
Σ_{i<n} ⌊F/(i+1)⌋` and, at a node `y = a/b` (`1 ≤ b ≤ a`) with mesh factor `m` and factorial
denominator `F = H!`,

    D = fractionalLog(a, b, m, F) = S(am, F) − S(bm, F),     D/F ≈ H_{am} − H_{bm} ≈ log(a/b).

The remainder of the window density at the node carries the log term `D/(b·φ(q)·F)`
(`WindowBridgeNode.logShare`, `WindowBridgeNodeSource.node_source_bridge`). Two such terms, of a node
source (mesh factor `m`, horizon `H`) and of a fixed source (mesh factor `m'`, horizon `H'`), are
compared here.

## The estimate

Move both harmonic differences to the common factorial `G = L!`, `L = H + H' + m·a·m'`
(`round_bounds_at`: `c·S(n, F) ≤ S(n, G) ≤ c·S(n, F) + n·c` for `G = cF`), and refine both meshes to
the common mesh `m·m'` (`LogRefinement.log_difference_bounds`: the harmonic difference at the finer
mesh is larger by at most `G/(bm)`). Cleared (`log_close_one`), with `bm = b·m`, `bm' = b·m'`:

    bm'·D·F' ≤ bm'·D'·F + bm'·(a m')·F + F F' + bm·bm'·F',

i.e. `D/F − D'/F' ≤ a m'/F' + 1/(bm') + bm/F`; symmetrically (`log_close_cleared`)

    bm·bm'·|D F' − D' F| ≤ logError = bm·bm'·(a m' F + b m F' + a m F' + b m' F) + (bm + bm')·F F',

that is `|D/F − D'/F'| ≤ 1/(bm) + 1/(bm') + (a + b)(m/F + m'/F')`.

## Results (arbitrary terms, arbitrary context)

* `log_chain`, `cancel_log`: the two algebraic steps (atoms only);
* `log_close_one`, `log_close_cleared`: the cleared estimate above for `1 ≤ b ≤ a`, `1 ≤ m, m'`;
* `log_close`: `|D/(bhF) − D'/(bhF')| ≤ logError/(bm·bm'·F·F'·b·h)` for `1 ≤ h`;
* `log_small`: **the two log terms within `2^{-ρ}`** when, with `T = 8·(k + 1)·2^ρ` and `a ≤ k·b`,

      T ≤ b·m,   T ≤ b·m',   b·m·(k + 1)·T ≤ F,   b·m'·(k + 1)·T ≤ F'.

Not proved here: nothing beyond the displayed hypotheses. Which meshes and horizons the two
remainders carry, and why these conditions hold at the nodes, is `NodeDensityFixed`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.NodeDensityFixedLog

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.AnalyticNumberTheory.Harmonic (S hB)
open LeanProofs.IPRA.AnalyticNumberTheory.HarmonicChebyshev (S_mono)
open GaussianDominantPairAlgebra (radiusPoint radius_congr)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono)
open GaussianRationalHorner (positive_product)
open GaussianRationalMetric (distanceBounded)
open PrimeRemainderFractionalHarmonicLog (fractionalLog)
open NodeCoefficientsRounding (round_bounds_at fact_dvd_fact)
open NodeCoefficientsPrefix (cleared_distance)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The cleared error of two log terms at mesh factors `m`, `m'` and factorials `F`, `F'`. -/
def logError (a b m m' F F' : PTm n) : PTm n :=
  b*m*(b*m')*(a*m'*F+b*m*F'+a*m*F'+b*m'*F)+(b*m+b*m')*(F*F')

/-- The log numerator is the exact difference of the two harmonic sums. -/
theorem log_split (a b m F : PTm n) (hab : Γ ⊢[PRAAx] le b a) :
    Γ ⊢[PRAAx] S (a*m) F ≐ S (b*m) F+fractionalLog a b m F :=
  eq_add_of_le (S_mono F (mul_le_mul_right m hab))

/-- The chain `c·D ≤ D_G(m) + c·bm ≤ D_G(m m') + c·bm ≤ D_G(m') + Q + c·bm ≤ c'·D' + c'·am' + Q + c·bm`. -/
theorem log_chain (sA sB D sAG sBG tA tB sA' sB' D' sAG' sBG' c c' bm am' Q : PTm n)
    (eD : Γ ⊢[PRAAx] sA ≐ sB+D) (eD' : Γ ⊢[PRAAx] sA' ≐ sB'+D')
    (r1 : Γ ⊢[PRAAx] le (c*sA) sAG) (r2 : Γ ⊢[PRAAx] le sBG (c*sB+bm*c))
    (b1 : Γ ⊢[PRAAx] le (sAG+tB) (tA+sBG)) (b2 : Γ ⊢[PRAAx] le (tA+sBG') (tB+sAG'+Q))
    (r3 : Γ ⊢[PRAAx] le sAG' (c'*sA'+am'*c')) (r4 : Γ ⊢[PRAAx] le (c'*sB') sBG') :
    Γ ⊢[PRAAx] le (c*D) (c'*D'+c'*am'+Q+c*bm) := by
  have eDc : Γ ⊢[PRAAx] c*sA ≐ c*(sB+D) := congrMul (.eqRefl c) eD
  have eDc' : Γ ⊢[PRAAx] c'*sA' ≐ c'*(sB'+D') := congrMul (.eqRefl c') eD'
  ipra_le! with [eDc, eDc', r1, r2, b1, b2, r3, r4]

/-- Clearing the chain by `F F' M'` and the common denominator `G = cF = c'F'`. -/
theorem cancel_log (w w' c c' F F' G M M' A Q : PTm n)
    (hG : Γ ⊢[PRAAx] le one G) (e1 : Γ ⊢[PRAAx] G ≐ c*F) (e2 : Γ ⊢[PRAAx] G ≐ c'*F')
    (hQ : Γ ⊢[PRAAx] le (Q*M') G)
    (chain : Γ ⊢[PRAAx] le (c*w) (c'*w'+c'*A+Q+c*M)) :
    Γ ⊢[PRAAx] le (M'*(w*F')) (M'*(w'*F)+M'*A*F+F*F'+M*M'*F') :=
  Common.mul_cancel_le hG (by ipra_le! with [chain, hQ, e1, e2])

/-- **One direction of the comparison of two log numerators.** -/
theorem log_close_one (a b m m' H H' : PTm n) (hb : Γ ⊢[PRAAx] le one b) (hab : Γ ⊢[PRAAx] le b a)
    (hm : Γ ⊢[PRAAx] le one m) (hm' : Γ ⊢[PRAAx] le one m') :
    Γ ⊢[PRAAx] le (b*m'*(fractionalLog a b m (fact H)*fact H'))
      (b*m'*(fractionalLog a b m' (fact H')*fact H)+b*m'*(a*m')*fact H+fact H*fact H'+
        b*m*(b*m')*fact H') := by
  have hL1 : Γ ⊢[PRAAx] le H (H+H'+m*(a*m')) := by ipra_le!
  have hL2 : Γ ⊢[PRAAx] le H' (H+H'+m*(a*m')) := by ipra_le!
  have hK1 : Γ ⊢[PRAAx] le (m'*(a*m)) (H+H'+m*(a*m')) := by ipra_le!
  have hK2 : Γ ⊢[PRAAx] le (m*(a*m')) (H+H'+m*(a*m')) := by ipra_le!
  have e1 : Γ ⊢[PRAAx] fact (H+H'+m*(a*m')) ≐ quo (fact (H+H'+m*(a*m'))) (fact H)*fact H :=
    (fact_dvd_fact hL1).eqTrans (mul_comm _ _)
  have e2 : Γ ⊢[PRAAx] fact (H+H'+m*(a*m')) ≐ quo (fact (H+H'+m*(a*m'))) (fact H')*fact H' :=
    (fact_dvd_fact hL2).eqTrans (mul_comm _ _)
  have hbm : Γ ⊢[PRAAx] le one (b*m) := positive_product _ _ hb hm
  have hbm' : Γ ⊢[PRAAx] le one (b*m') := positive_product _ _ hb hm'
  have R1 := round_bounds_at (Γ := Γ) (a*m) _ (fact H) _ e1
  have R2 := round_bounds_at (Γ := Γ) (b*m) _ (fact H) _ e1
  have R3 := round_bounds_at (Γ := Γ) (a*m') _ (fact H') _ e2
  have R4 := round_bounds_at (Γ := Γ) (b*m') _ (fact H') _ e2
  have B1 := (LogRefinement.log_difference_bounds (Γ := Γ) (m := b*m) (X := a*m) (K := m')
    (L := H+H'+m*(a*m')) (Common.pos_of_one_le hbm) (mul_le_mul_right m hab)
    (Common.pos_of_one_le hm') hK1).andE₁
  have B2 := (LogRefinement.log_difference_bounds (Γ := Γ) (m := b*m') (X := a*m') (K := m)
    (L := H+H'+m*(a*m')) (Common.pos_of_one_le hbm') (mul_le_mul_right m' hab)
    (Common.pos_of_one_le hm) hK2).andE₂
  have t1 : Γ ⊢[PRAAx] S (m'*(a*m)) (fact (H+H'+m*(a*m'))) ≐ S (m*(a*m')) (fact (H+H'+m*(a*m'))) :=
    congrAp2 (sumF hB) (by ipra_ring) (.eqRefl _)
  have t2 : Γ ⊢[PRAAx] S (m'*(b*m)) (fact (H+H'+m*(a*m'))) ≐ S (m*(b*m')) (fact (H+H'+m*(a*m'))) :=
    congrAp2 (sumF hB) (by ipra_ring) (.eqRefl _)
  have B1' := le_congr (congrAdd (.eqRefl _) t2) (congrAdd t1 (.eqRefl _)) B1
  have chain := log_chain _ _ _ _ _ _ _ _ _ _ _ _ _ _ (b*m) (a*m') _
    (log_split a b m (fact H) hab) (log_split a b m' (fact H') hab)
    R1.andE₁ R2.andE₂ B1' B2 R3.andE₂ R4.andE₁
  exact cancel_log _ _ _ _ (fact H) (fact H') _ (b*m) (b*m') (a*m') _
    (GammaEulerMesh.factorial_positive _) e1 e2 (Division.quo_mul_le (Common.pos_of_one_le hbm')) chain

/-- **The two log numerators, cleared**: `bm·bm'·|D F' − D' F| ≤ logError`. -/
theorem log_close_cleared (a b m m' H H' : PTm n) (hb : Γ ⊢[PRAAx] le one b) (hab : Γ ⊢[PRAAx] le b a)
    (hm : Γ ⊢[PRAAx] le one m) (hm' : Γ ⊢[PRAAx] le one m') :
    Γ ⊢[PRAAx] le (b*m*(b*m')*(fractionalLog a b m (fact H)*fact H'))
        (b*m*(b*m')*(fractionalLog a b m' (fact H')*fact H)+logError a b m m' (fact H) (fact H')) ⋏
      le (b*m*(b*m')*(fractionalLog a b m' (fact H')*fact H))
        (b*m*(b*m')*(fractionalLog a b m (fact H)*fact H')+logError a b m m' (fact H) (fact H')) := by
  have A := mul_le_mul_left (b*m) (log_close_one a b m m' H H' hb hab hm hm')
  have B := mul_le_mul_left (b*m') (log_close_one a b m' m H' H hb hab hm' hm)
  exact .andI (by ipra_le! with [A] using [logError]) (by ipra_le! with [B] using [logError])

/-- **The two log terms**: `|D/(bhF) − D'/(bhF')| ≤ logError/(bm·bm'·F·F'·b·h)`. -/
theorem log_close (a b m m' H H' h : PTm n) (hb : Γ ⊢[PRAAx] le one b) (hab : Γ ⊢[PRAAx] le b a)
    (hm : Γ ⊢[PRAAx] le one m) (hm' : Γ ⊢[PRAAx] le one m') (hh : Γ ⊢[PRAAx] le one h) :
    Γ ⊢[PRAAx] distanceBounded (radiusPoint (fractionalLog a b m (fact H)) (b*h*fact H))
      (radiusPoint (fractionalLog a b m' (fact H')) (b*h*fact H'))
      (logError a b m m' (fact H) (fact H')) (b*m*(b*m')*fact H*fact H'*b*h) := by
  have c := log_close_cleared a b m m' H H' hb hab hm hm'
  have hF : Γ ⊢[PRAAx] le one (fact H) := GammaEulerMesh.factorial_positive _
  have hF' : Γ ⊢[PRAAx] le one (fact H') := GammaEulerMesh.factorial_positive _
  have d := cleared_distance (fractionalLog a b m (fact H)) (fractionalLog a b m' (fact H'))
    (fact H) one (fact H') one b h (b*m) (b*m') (logError a b m m' (fact H) (fact H'))
    hF (le_refl one) hF' (le_refl one) hb hh (positive_product _ _ hb hm) (positive_product _ _ hb hm')
    (by ipra_le! with [c.andE₁]) (by ipra_le! with [c.andE₂])
  exact distance_congr (radius_congr (.eqRefl _) (by ipra_ring)) (radius_congr (.eqRefl _) (by ipra_ring))
    (.eqRefl _) (by ipra_ring) d

/-- **The two log terms within `2^{-ρ}`**, with `T = 8·(k + 1)·V`: from `a ≤ k b`, `T ≤ bm`, `T ≤ bm'`,
`bm·(k + 1)·T ≤ F`, `bm'·(k + 1)·T ≤ F'`. -/
theorem log_small (a b m m' H H' h k V : PTm n) (hb : Γ ⊢[PRAAx] le one b) (hab : Γ ⊢[PRAAx] le b a)
    (hak : Γ ⊢[PRAAx] le a (k*b))
    (hm : Γ ⊢[PRAAx] le one m) (hm' : Γ ⊢[PRAAx] le one m') (hh : Γ ⊢[PRAAx] le one h)
    (hV : Γ ⊢[PRAAx] le one V)
    (hT : Γ ⊢[PRAAx] le (num 8*(succ k*V)) (b*m)) (hT' : Γ ⊢[PRAAx] le (num 8*(succ k*V)) (b*m'))
    (hF : Γ ⊢[PRAAx] le (b*m*(succ k*(num 8*(succ k*V)))) (fact H))
    (hF' : Γ ⊢[PRAAx] le (b*m'*(succ k*(num 8*(succ k*V)))) (fact H')) :
    Γ ⊢[PRAAx] distanceBounded (radiusPoint (fractionalLog a b m (fact H)) (b*h*fact H))
      (radiusPoint (fractionalLog a b m' (fact H')) (b*h*fact H')) one V := by
  have hF1 : Γ ⊢[PRAAx] le one (fact H) := GammaEulerMesh.factorial_positive _
  have hF1' : Γ ⊢[PRAAx] le one (fact H') := GammaEulerMesh.factorial_positive _
  have hbm : Γ ⊢[PRAAx] le one (b*m) := positive_product _ _ hb hm
  have hbm' : Γ ⊢[PRAAx] le one (b*m') := positive_product _ _ hb hm'
  have hDen : Γ ⊢[PRAAx] le one (b*m*(b*m')*fact H*fact H'*b*h) :=
    positive_product _ _ (positive_product _ _ (positive_product _ _ (positive_product _ _
      (positive_product _ _ hbm hbm') hF1) hF1') hb) hh
  have g1 : Γ ⊢[PRAAx] le (b*m*(b*m')*(num 8*(succ k*V))*(a*(m'*fact H)))
      (b*m*(b*m')*(num 8*(succ k*V))*(k*b*(m'*fact H))) :=
    mul_le_mul_left _ (mul_le_mul_right _ hak)
  have g2 : Γ ⊢[PRAAx] le (b*m*(b*m')*(num 8*(succ k*V))*(a*(m*fact H')))
      (b*m*(b*m')*(num 8*(succ k*V))*(k*b*(m*fact H'))) :=
    mul_le_mul_left _ (mul_le_mul_right _ hak)
  have g3 : Γ ⊢[PRAAx] le (b*m*(b*m')*fact H*(b*m'*(succ k*(num 8*(succ k*V)))))
      (b*m*(b*m')*fact H*fact H') := mul_le_mul_left _ hF'
  have g4 : Γ ⊢[PRAAx] le (b*m*(b*m')*fact H'*(b*m*(succ k*(num 8*(succ k*V)))))
      (b*m*(b*m')*fact H'*fact H) := mul_le_mul_left _ hF
  have g5 : Γ ⊢[PRAAx] le (b*m*fact H*fact H'*(num 8*(succ k*V))) (b*m*fact H*fact H'*(b*m')) :=
    mul_le_mul_left _ hT'
  have g6 : Γ ⊢[PRAAx] le (b*m'*fact H*fact H'*(num 8*(succ k*V))) (b*m'*fact H*fact H'*(b*m)) :=
    mul_le_mul_left _ hT
  have ET : Γ ⊢[PRAAx] le (logError a b m m' (fact H) (fact H')*(num 8*(succ k*V)))
      (num 4*(b*m*(b*m')*fact H*fact H')) := by
    ipra_le! with [g1, g2, g3, g4, g5, g6] using [logError]
  have k1 : Γ ⊢[PRAAx] le (logError a b m m' (fact H) (fact H')*V*one)
      (logError a b m m' (fact H) (fact H')*V*succ k) := mul_le_mul_left _ (Common.one_le_succ k)
  have q : Γ ⊢[PRAAx] le (b*m*(b*m')*fact H*fact H'*one) (b*m*(b*m')*fact H*fact H'*(b*h)) :=
    mul_le_mul_left _ (positive_product _ _ hb hh)
  have hP : Γ ⊢[PRAAx] le one (b*m*(b*m')*fact H*fact H') :=
    positive_product _ _ (positive_product _ _ (positive_product _ _ hbm hbm') hF1) hF1'
  exact distance_radius_mono _ _ _ _ _ _ hDen hV (by ipra_le! with [ET, k1, q, hP])
    (log_close a b m m' H H' h hb hab hm hm' hh)

#print axioms log_close_one
#print axioms log_close_cleared
#print axioms log_close
#print axioms log_small

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.NodeDensityFixedLog
