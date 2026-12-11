import IPRADerivations.AnalyticNumberTheory.GRH.Completion.FarRightPoint
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.FarRightPrincipalChart
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourRightAtomBound

/-! Convert a right-strip determinant comparison on a prescribed grid
into the pointwise formula for its actual split root lists. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourFixedMellinRoots

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (append length)
open FarRightLinks (natural_inverse natural_reciprocal_bound table_link)
open FarRightPoint (far_right_point)
open FarRightPrincipalChart (chart_atom_factor chart_point_inverse chart_shift_inverse)
open FarRightSums (untwistedRoots twistedRoots)
open FarRightValue (windowSide)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianExponentialReference (dyadic_weaken)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono_same)
open GaussianRationalHorner (canonical qadd qmul)
open GaussianRationalMetric (distanceBounded qsub)
open GaussianRationalReciprocal (qone reciprocal)
open GaussianRationalRootLogDerivative (rootSum)
open GeneratedExponentTables (count)
open MellinBridgePower (mellinPoint atomFactor)
open MellinTwistModel (twistedCharacterSum)
open PrimeRemainderTwistOrdinal (table)
open PrimeRemainderTwistValidity (twist_table_live)
open PrimeWindowTowerCharactersSum (characterSum)
open QuadraticRightBoxGrid (centeredVertex)
open RetainedTaylorUniformDerivativeBound (derivativeCap)
open RHContourRightAtomBound (atom_unit_bound)
open WeightedContourNode (chartModel)
open WeightedContourRH (chartOrigin)
open WeightedContourTables (chartPoint chartPole)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The determinant identity on the prescribed quadrature fixes the
nonprincipal root lists. The separate principal comparison supplies
the root list of its prescribed split. -/
theorem model_against_window_unit (q d J a b j k m K rb κ Q P Rp εp : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hd : Γ ⊢[PRAAx] Primes.prime d)
    (odd : Γ ⊢[PRAAx] par d ≐ one) (cop : Γ ⊢[PRAAx] gcd q d ≐ one)
    (hb : Γ ⊢[PRAAx] le one b) (left : Γ ⊢[PRAAx] le (two*b) a)
    (right : Γ ⊢[PRAAx] le a (num 3*b)) (vert : Γ ⊢[PRAAx] le j (two*b))
    (hk : Γ ⊢[PRAAx] le (num 550) k) (hm : Γ ⊢[PRAAx] le m (succ k))
    (hQ : Γ ⊢[PRAAx] canonical Q) :
    let r0 := chartOrigin J
    let z := centeredVertex J b one a j
    let f := StandardGaussianFiniteFolds.naturalPoint (succ (count q))
    let I := atomFactor (mellinPoint a b j (b*one) b) (b*b)
    (Γ ⊢[PRAAx] distanceBounded (qmul f Q)
      (qmul I (qsub (qadd (characterSum q J (succ k) z) P) (twistedCharacterSum q d J (succ k) z)))
      one (unit m)) →
    (Γ ⊢[PRAAx] distanceBounded P
      (qsub (reciprocal (qsub (chartPoint r0 z) qone)) (rootSum Rp (length Rp) z)) εp (unit m)) →
    (Γ ⊢[PRAAx] distanceBounded
      (chartModel K rb κ f r0 (append (untwistedRoots q J k) Rp) (twistedRoots q d J k) z)
      (windowSide K (chartPole r0 rb) κ f (chartPoint r0 z) Q)
      (one+(count q*(num 8+derivativeCap q J*(num 8*(two*num 8)))+εp+
        succ (count q)*(num 8+derivativeCap (q*d) J*(num 8*(two*num 8))))) (unit m)) := by
  intro r0 z f I window principal
  have ha : Γ ⊢[PRAAx] lt b a := by ipra_le sl left + sl hb
  have hright := le_trans right (mul_le_mul_right b (show Γ ⊢[PRAAx] le (num 3) (num 4) by ipra_le!))
  have hj : Γ ⊢[PRAAx] le j (two*(b*one)) := le_congr (.eqRefl _) (by ipra_ring) vert
  have hH : Γ ⊢[PRAAx] le one (J+num 8) := by ipra_le!
  have hqd := Common.one_le_mul q d hq (le_trans Common.one_le_two hd.andE₁)
  have near := far_right_point q d J k z r0 K rb κ f Q I P Rp one _ εp _ one one (unit m)
    (unit_positive m) (chart_point_inverse J a b j one hb (le_of_lt ha)) (chart_shift_inverse J a b j one hb ha)
    (natural_inverse (count q)) hQ (chart_atom_factor J a b j one hb ha)
    (atom_unit_bound J a b j one hb left) (natural_reciprocal_bound (count q)) window
    (fun o => dyadic_weaken _ _ _ m (succ k) hm.wk
      (table_link q o J k b one a j (Common.pos_of_one_le hq).wk Prf.hyp0 hb.wk left.wk hright.wk
        hj.wk hH.wk hk.wk))
    (fun o => dyadic_weaken _ _ _ m (succ k) hm.wk
      (table_link (q*d) (entry (table q d) o) J k b one a j (Common.pos_of_one_le hqd).wk
        (twist_table_live q d o hq.wk hd.wk odd.wk cop.wk Prf.hyp0).andE₁
        hb.wk left.wk hright.wk hj.wk hH.wk hk.wk))
    principal
  exact distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _) near

theorem model_against_window (q d J a b j k m K rb κ Q P Rp εp : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hd : Γ ⊢[PRAAx] Primes.prime d)
    (odd : Γ ⊢[PRAAx] par d ≐ one) (cop : Γ ⊢[PRAAx] gcd q d ≐ one)
    (hb : Γ ⊢[PRAAx] le one b) (left : Γ ⊢[PRAAx] le (two*b) a)
    (right : Γ ⊢[PRAAx] le a (num 3*b)) (vert : Γ ⊢[PRAAx] le j (two*b))
    (hk : Γ ⊢[PRAAx] le (num 550) k) (hm : Γ ⊢[PRAAx] le m (succ k))
    (hQ : Γ ⊢[PRAAx] canonical Q) :
    let r0 := chartOrigin J
    let z := centeredVertex J b one a j
    let f := StandardGaussianFiniteFolds.naturalPoint (succ (count q))
    let I := atomFactor (mellinPoint a b j (b*one) b) (b*b)
    (Γ ⊢[PRAAx] distanceBounded (qmul f Q)
      (qmul I (qsub (qadd (characterSum q J (succ k) z) P) (twistedCharacterSum q d J (succ k) z)))
      one (unit m)) →
    (Γ ⊢[PRAAx] distanceBounded P
      (qsub (reciprocal (qsub (chartPoint r0 z) qone)) (rootSum Rp (length Rp) z)) εp (unit m)) →
    (Γ ⊢[PRAAx] distanceBounded
      (chartModel K rb κ f r0 (append (untwistedRoots q J k) Rp) (twistedRoots q d J k) z)
      (windowSide K (chartPole r0 rb) κ f (chartPoint r0 z) Q)
      (one*(one+(b*b*(b*b))*(count q*(num 8+derivativeCap q J*(num 8*(two*num 8)))+εp+
        succ (count q)*(num 8+derivativeCap (q*d) J*(num 8*(two*num 8)))))) (unit m)) := by
  intro r0 z f I window principal
  have near := model_against_window_unit q d J a b j k m K rb κ Q P Rp εp hq hd odd cop hb left
    right vert hk hm hQ window principal
  let E := count q*(num 8+derivativeCap q J*(num 8*(two*num 8)))+εp+
    succ (count q)*(num 8+derivativeCap (q*d) J*(num 8*(two*num 8)))
  have hb₂ := Common.one_le_mul _ _ hb hb
  have hb₄ := Common.one_le_mul _ _ hb₂ hb₂
  have order := add_le_add_left one (mul_le_mul_right E hb₄)
  exact distance_radius_mono_same (unit_positive m)
    (le_congr (congrAdd (.eqRefl _) (one_mul E)) (one_mul _).eqSymm order) near

#print axioms model_against_window_unit
#print axioms model_against_window

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourFixedMellinRoots
