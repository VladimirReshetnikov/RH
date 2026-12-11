import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourMellinLogIncrement
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourMellinLogProduct
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderMellinPowerCell

/-! Each actual Mellin panel satisfies the power-times-logarithm
product rule to second order in the dyadic mesh. -/

set_option autoImplicit false
set_option maxHeartbeats 1350000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourMellinLogCell

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded)
open GaussianEulerCompactPowerMajorant (majorant original_power_observation)
open GaussianEulerExponentCompactBounds (source)
open GaussianEulerIntegrandName (coefficient coefficient_bound)
open GaussianEulerPowerIncrement (point curvature)
open GaussianGammaEulerHeadShift (shifted)
open GaussianPositiveRationalLogarithm (fraction sample)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_radius_mono_den
  distance_triangle_same norm_from_distance_same)
open GaussianRationalHorner (positive_product qadd qmul)
open GaussianRationalMetric (bounded distanceBounded qsub)
open GaussianRationalReciprocal (bound_congr bounded_product_one_left)
open GaussianRationalRoundedPower (distance_mul_left)
open PrimeRemainderMellinPowerCell (panel primitive_cell power_shift_diagonal clockCost numerator denominator)
open RHContourMellinLogIncrement (log_increment)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def powerCost (R T : PTm n) := curvature R one T one+clockCost R T
def dropCost (R T : PTm n) := powerCost R T+(R+one)*majorant R one T
def cellCost (R T A : PTm n) := A*powerCost R T+(majorant R one T*num 19+(dropCost R T+two*(T+one)))
def logPanel (p z B a b L : PTm n) := qmul (radiusPoint one b) (qmul (point p z B a b) L)

theorem log_product_cell (p t z R B T a b L M A : PTm n)
    (src : Γ ⊢[PRAAx] source (shifted z B) R B one)
    (body : Γ ⊢[PRAAx] source z R B one)
    (hb : Γ ⊢[PRAAx] le one b) (ha : Γ ⊢[PRAAx] le b a)
    (last : Γ ⊢[PRAAx] le (a+one) (T*b)) (small : Γ ⊢[PRAAx] le (R+one) a)
    (pClock : Γ ⊢[PRAAx] le (b*b) (unit p)) (tClock : Γ ⊢[PRAAx] le (b*b) (unit t))
    (hL : Γ ⊢[PRAAx] bounded L A one)
    (logL : Γ ⊢[PRAAx] distanceBounded L (sample t a b) (num 8) (unit t))
    (logM : Γ ⊢[PRAAx] distanceBounded M (sample t (a+one) b) (num 8) (unit t)) :
    let Y := shifted z B
    let X := point p Y B a b
    let Z := point p Y B (a+one) b
    Γ ⊢[PRAAx] distanceBounded (qsub (qmul Z M) (qmul X L))
      (qadd (qmul (coefficient Y B) (logPanel p z B a b L)) (panel p z B a b))
      (cellCost R T A) (b*b) := by
  intro Y X Z
  let D := b*b
  let U := unit p
  let V := unit t
  let W := majorant R one T
  let P := panel p z B a b
  let c := coefficient Y B
  let f := fraction one a
  have ha₁ := le_trans hb ha
  have hp := unit_positive (Γ := Γ) p
  have ht := unit_positive (Γ := Γ) t
  have hD := positive_product _ _ hb hb
  have lo : Γ ⊢[PRAAx] GaussianCompactLogarithmBounds.domain a b one T :=
    .andI (.andI ha₁ hb) (.andI (le_congr (.eqRefl _) (one_mul a).eqSymm ha) (le_trans (le_add_right _ _) last))
  have lo' : Γ ⊢[PRAAx] GaussianCompactLogarithmBounds.domain (a+one) b one T :=
    .andI (.andI (le_trans ha₁ (le_add_right _ _)) hb)
      (.andI (le_congr (.eqRefl _) (one_mul (a+one)).eqSymm (le_trans ha (le_add_right _ _))) last)
  have matrix := primitive_cell p z R B T a b
    (.andI src (.andI lo (.andI lo' (le_congr (Common.mul_one_right _).eqSymm (.eqRefl _) small))))
  have power : Γ ⊢[PRAAx] distanceBounded (qsub Z X) (qmul c P) (powerCost R T) D :=
    distance_radius_mono _ _ _ _ _ _ (positive_product _ _ hD hp) hD
      (by dsimp only [D,U,powerCost,numerator,denominator]; ipra_le (𝔞 (clockCost R T)*𝔞 b*𝔞 b)*sl pClock) matrix
  have log : Γ ⊢[PRAAx] distanceBounded (qsub M L) f (num 19) D :=
    distance_radius_mono _ _ _ _ _ _ (positive_product _ _ hD ht) hD
      (by dsimp only [D,V]; ipra_le (18*𝔞 b*𝔞 b)*sl tClock) (log_increment t a b L M hb ha logL logM)
  have hZ : Γ ⊢[PRAAx] bounded Z W one := original_power_observation p Y R B one T (a+one) b src lo'
  have rawPanel := bounded_product_one_left hb (original_power_observation p z R B one T a b body lo)
    (radius_bounded one b hb)
  have panelNorm : Γ ⊢[PRAAx] bounded P W b :=
    bound_congr (GaussianRationalPowerAlgebra.qmul_commutative _ _) (Common.mul_one_right W) (.eqRefl _) rawPanel
  have normP : Γ ⊢[PRAAx] bounded (qmul c P) ((R+one)*W) b :=
    bounded_product_one_left hb (coefficient_bound Y R B src.andE₁ src.andE₂.andE₂) panelNorm
  have grow : Γ ⊢[PRAAx] le b D := le_congr (Common.mul_one_right b) (.eqRefl _) (mul_le_mul_left b hb)
  have variation := norm_from_distance_same hb (distance_radius_mono_den hb grow power) normP
  have fBound : Γ ⊢[PRAAx] bounded f one b :=
    GaussianCoefficientNameBounds.bounded_radius_mono_den hb ha
      (bound_congr (GaussianEulerDecayFactorBounds.fraction_is_radius_point one a ha₁).eqSymm
        (.eqRefl _) (.eqRefl _) (radius_bounded one a ha₁))
  have first : Γ ⊢[PRAAx] distanceBounded (qmul Z f) (qmul X f) (dropCost R T) D :=
    distance_congr (GaussianRationalPowerAlgebra.qmul_commutative _ _) (GaussianRationalPowerAlgebra.qmul_commutative _ _)
      (one_mul _) (.eqRefl _) (distance_mul_left hb hb fBound variation)
  have exactScale : Γ ⊢[PRAAx] qmul f (qmul (fraction a b) (point p z B a b)) ≐ P := by
    dsimp only [f,P]
    ipra_gauss_eq with [ha₁,hb] using [panel,GaussianDominantPairAlgebra.radiusNumerator]
  have second := distance_congr (GaussianRationalPowerAlgebra.qmul_commutative _ _) exactScale (one_mul _) (.eqRefl _)
    (distance_mul_left hb hp fBound (power_shift_diagonal p z B a b T (.andI body.andE₁ (.andI ha₁ hb)) lo.andE₂.andE₂))
  have second' := distance_radius_mono_den hD (mul_le_mul_left b (le_trans grow pClock)) second
  have rest := distance_triangle_same _ _ _ _ _ _ hD first second'
  have exactLog : Γ ⊢[PRAAx] qmul L (qmul c P) ≐ qmul c (logPanel p z B a b L) := by
    dsimp only [P]
    ipra_gauss_eq using [logPanel,panel]
  exact RHContourMellinLogProduct.step X Z L M (qmul c P) f _ P W A (powerCost R T) (num 19) _ D
    hD hZ hL power log rest exactLog

#print axioms log_product_cell

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourMellinLogCell
