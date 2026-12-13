import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaWeightGauge
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaWeightFactor

/-! The displaced gauge times the Hermitian factor approaches
the fixed damping. Use the actual inner multiplication clock, so
no size bound on its sample-dependent normalizer enters the cost. -/

set_option autoImplicit false
set_option maxHeartbeats 320000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaWeightProduct

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianEulerDecayGlobalIncrement (observation_bound)
open GaussianExponentialReference (unit_monotone)
open GaussianFastValueCut (exponent name_canonical)
open GaussianNameArithmetic (multiplyF multiplyData multiplyModulus multiply_at product_distance)
open GaussianNameBounds (U sample_bound)
open GaussianNameEquivalence (point_at_later)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono_den distance_triangle_same)
open GaussianRationalHorner (qmul_canonical canonical)
open GaussianRationalMetric (distanceBounded bounded)
open GaussianRationalReciprocal (bound_congr)
open GaussianReciprocalHorner (qmul_one_right)
open TerminalVacuumJacobiChartOverlap (gF gData tF)
open TerminalVacuumJacobiCoefficient (coefficient_range)
open TerminalVacuumJacobiHermitianBasis (denominator_positive)
open TerminalVacuumJacobiHermitianSection (factor_at factorData factorClock)
open TerminalVacuumJacobiSigmaNormalize (damping damping_name)
open TerminalVacuumJacobiSigmaWeightDecay (cost)
open TerminalVacuumJacobiSigmaWeightFactor (factor_close)
open TerminalVacuumJacobiSigmaWeightGauge (error gauge_close)
open TerminalVacuumJacobiSignedGeometry (size)
open private recode_fixed from IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiQuotientName

variable {n : ℕ} {Γ : List (Fm PTm n)}

abbrev pairF : PR 2 := multiplyF gF tF
def pairData (m d H : PTm n) (u v : ZT n) :=
  multiplyData gF tF (gData (two*m) d (m*H) u v) (factorData (two*m) d u v)

def charge (d H : PTm n) := error d H*two+U tF (damping d H)*cost (one+d)

private theorem factor_bound (N d j : PTm n) (u v : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    Γ ⊢[PRAAx] bounded (ap2 tF j (factorData N d u v)) two one := by
  let p := factorClock d j u v
  have hD := Common.one_le_mul _ _ (coefficient_range d p hd).andE₁ (denominator_positive d N hd hN)
  exact bound_congr (factor_at _ _ _ _ _).eqSymm (.eqRefl _) (.eqRefl _) (observation_bound p _ _ hD)

theorem product_close (m d H t j : PTm n) (u v : ZT n)
    (hm : Γ ⊢[PRAAx] le one m) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (small : Γ ⊢[PRAAx] le (unit t*size u v) m) (late : Γ ⊢[PRAAx] le t j) :
    Γ ⊢[PRAAx] distanceBounded (ap2 pairF j (pairData m d H u v))
      (ap2 tF j (damping d H)) (charge d H+two) (unit t) := by
  let x := gData (two*m) d (m*H) u v
  let y := factorData (two*m) d u v
  let k := exponent (multiplyModulus gF tF x y) j
  have jk : Γ ⊢[PRAAx] le j k := le_add_right _ _
  have hk := le_trans late jk
  have ht := damping_name d H hd
  have hU := unit_positive (Γ := Γ) t
  have h := product_distance _ _ _ _ _ _ _ _ _ hU
    (gauge_close m d H t k u v hm hd small hk) (factor_close m d t k u v hm hd small hk)
    (factor_bound _ _ _ _ _ (Common.one_le_mul _ _ Common.one_le_two hm) hd)
    (sample_bound tF _ k ht)
  have read := (multiply_at (Γ := Γ) gF tF x y j).eqTrans
    (recode_fixed _ (qmul_canonical (ap2 gF k x) (ap2 tF k y)))
  have can : Γ ⊢[PRAAx] canonical (ap2 tF k (damping d H)) := name_canonical _ _ _ _
  have turn := distance_congr read.eqSymm (qmul_one_right _ can) (.eqRefl _) (.eqRefl _) h
  exact distance_triangle_same _ _ _ _ _ _ hU turn
    (distance_radius_mono_den hU (unit_monotone late) (point_at_later tF _ j k ht jk))

#print axioms product_close

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaWeightProduct
