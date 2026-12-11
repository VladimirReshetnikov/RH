import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOrdinaryDirichletTail
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.CharacterSamples.RawCharacterCofinalTail

/-! Sum the exact Legendre Dirichlet shells between arbitrary cutoffs. -/

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOrdinaryDirichletCofinal

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive subst_unit)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono_den distance_symmetric distance_triangle_same)
open GaussianRationalFiniteSum (sum_index_congr)
open GaussianRationalMetric (bounded distanceBounded)
open RawCharacterCofinalTail (geometricRows geometricObservation geometric_cofinal_bound)
open TwistThetaOrdinaryDirichletTail (weightedPrefix subst_weightedPrefix shell_geometric)
open TwistThetaPrimePrefixRadius (radius)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def cost (d R : PTm n) : PTm n := two*radius d*(num 6+num 3*(num 3*R+two))
ipra_subst cost [radius, TwistCharacterPowerBound.dyadicExponent, isqrt, two,
  ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]

private theorem fourfold (u : PTm n) :
    Γ ⊢[PRAAx] unit (two*succ u) ≐ num 4*unit (two*u) :=
  (congrAp2 powF (by ipra_ring) (.eqRefl two)).eqTrans
    ((pw_add two two (two*u)).eqTrans (congrMul (pw_numeral 2 2) (.eqRefl _)))

private theorem prefix_index (d K p a b tpos tneg den : PTm n) {N H : PTm n}
    (h : Γ ⊢[PRAAx] N ≐ H) :
    Γ ⊢[PRAAx] weightedPrefix N d K p a b tpos tneg den ≐ weightedPrefix H d K p a b tpos tneg den :=
  sum_index_congr _ h (.eqRefl _)

private theorem partial_band (N d K p a b tpos tneg den R u : PTm n)
    (hp : Γ ⊢[PRAAx] Primes.prime d) (odd : Γ ⊢[PRAAx] par d ≐ one)
    (hb : Γ ⊢[PRAAx] le one b) (hab : Γ ⊢[PRAAx] le b (two*a)) (hden : Γ ⊢[PRAAx] le one den)
    (hR : Γ ⊢[PRAAx] bounded (ComplexPhase.coefficient tpos tneg den) R one)
    (hRs : Γ ⊢[PRAAx] le R (unit (two*u)))
    (lo : Γ ⊢[PRAAx] le (unit (two*u)) N)
    (hi : Γ ⊢[PRAAx] le N (unit (two*succ u)))
    (clock : Γ ⊢[PRAAx] le (two*u) p) :
    Γ ⊢[PRAAx] distanceBounded (weightedPrefix N d K p a b tpos tneg den)
      (weightedPrefix (unit (two*u)) d K p a b tpos tneg den) (cost d R) (unit u) := by
  let Y := unit (two*u)
  let H := monus N Y
  have exactCut : Γ ⊢[PRAAx] N ≐ Y+H := eq_add_of_le lo
  have room : Γ ⊢[PRAAx] le (Y+H) (Y+num 3*Y) :=
    le_congr exactCut (show Γ ⊢[PRAAx] unit (two*succ u) ≐ Y+num 3*Y from
      (fourfold u).eqTrans (by ipra_ring)) hi
  have hH : Γ ⊢[PRAAx] le H (num 3*Y) := by ipra_le sl room
  have shell := shell_geometric Y H d K p a b tpos tneg den R u (num 3)
    hp odd hb hab hden hR hRs (le_refl Y) hH clock
  exact distance_congr (prefix_index d K p a b tpos tneg den exactCut.eqSymm) (.eqRefl _)
    (.eqRefl _) (.eqRefl _) shell

private theorem dyadic_read (d K p a b tpos tneg den u : PTm n) :
    Γ ⊢[PRAAx] geometricObservation TwistThetaOrdinaryDirichletTail.body one
      (TwistThetaOrdinaryDirichletTail.data d K p a b tpos tneg den) two u ≐
      weightedPrefix (unit (two*u)) d K p a b tpos tneg den :=
  sum_index_congr _ (one_mul _) (.eqRefl _)

theorem dyadic_distance (d K p a b tpos tneg den R u s : PTm n)
    (hp : Γ ⊢[PRAAx] Primes.prime d) (odd : Γ ⊢[PRAAx] par d ≐ one)
    (hb : Γ ⊢[PRAAx] le one b) (hab : Γ ⊢[PRAAx] le b (two*a)) (hden : Γ ⊢[PRAAx] le one den)
    (hR : Γ ⊢[PRAAx] bounded (ComplexPhase.coefficient tpos tneg den) R one)
    (hRs : Γ ⊢[PRAAx] le R (unit (two*u))) (clock : Γ ⊢[PRAAx] le (two*(u+s)) p) :
    Γ ⊢[PRAAx] distanceBounded (weightedPrefix (unit (two*(u+s))) d K p a b tpos tneg den)
      (weightedPrefix (unit (two*u)) d K p a b tpos tneg den) (two*cost d R) (unit u) := by
  let f := TwistThetaOrdinaryDirichletTail.body
  let x := TwistThetaOrdinaryDirichletTail.data d K p a b tpos tneg den
  have hp' := LeanProofs.IPRA.AnalyticNumberTheory.Fermat.prime_shift hp
  have rows : Γ ⊢[PRAAx] geometricRows f one x two u s (cost d R) := by
    ipra_enter [hi] with [odd, hb, hab, hden, hR, hRs, clock] using [geometricRows, f, x,
      RawCharacterCofinalTail.subst_geometricObservation, TwistThetaOrdinaryDirichletTail.subst_data,
      ComplexPhase.subst_coefficient, subst_cost, subst_unit]
    ipra_scope i sh Δ
    let j := sh u+i
    have lo := le_add_right (Γ := Δ) (sh u) i
    have hi' := add_le_add₂ (le_refl (sh u)) (le_of_lt hi)
    have hU := GaussianExponentialReference.unit_monotone (mul_le_mul_left two lo)
    have hr := le_trans hRs hU
    have hc := le_trans (mul_le_mul_left two hi') clock
    have step := partial_band (unit (two*succ j)) (sh d) (sh K) (sh p) (sh a) (sh b)
      (sh tpos) (sh tneg) (sh den) (sh R) j hp'.wk odd hb hab hden hR hr
      (GaussianExponentialReference.unit_monotone (mul_le_mul_left two (le_succ_self j))) (le_refl _) hc
    have index : Δ ⊢[PRAAx] unit (two*succ j) ≐ unit (two*(sh u+succ i)) :=
      congrAp2 powF (congrMul (.eqRefl _) (add_succ (sh u) i).eqSymm) (.eqRefl _)
    exact distance_congr ((prefix_index (sh d) (sh K) (sh p) (sh a) (sh b) (sh tpos) (sh tneg) (sh den) index).eqTrans
      (dyadic_read (sh d) (sh K) (sh p) (sh a) (sh b) (sh tpos) (sh tneg) (sh den) (sh u+succ i)).eqSymm)
      (dyadic_read (sh d) (sh K) (sh p) (sh a) (sh b) (sh tpos) (sh tneg) (sh den) j).eqSymm
      (.eqRefl _) (.eqRefl _) step
  exact distance_congr (dyadic_read d K p a b tpos tneg den (u+s))
    (dyadic_read d K p a b tpos tneg den u) (.eqRefl _) (.eqRefl _)
    (geometric_cofinal_bound f one x two u s (cost d R) rows)

/-- Endpoints may fall anywhere in the first and last geometric bands.
There is no divisibility restriction on either cutoff. -/
theorem arbitrary_cutoff_distance (A B d K p a b tpos tneg den R u v : PTm n)
    (hp : Γ ⊢[PRAAx] Primes.prime d) (odd : Γ ⊢[PRAAx] par d ≐ one)
    (hb : Γ ⊢[PRAAx] le one b) (hab : Γ ⊢[PRAAx] le b (two*a)) (hden : Γ ⊢[PRAAx] le one den)
    (hR : Γ ⊢[PRAAx] bounded (ComplexPhase.coefficient tpos tneg den) R one)
    (hRs : Γ ⊢[PRAAx] le R (unit (two*u)))
    (aLo : Γ ⊢[PRAAx] le (unit (two*u)) A) (aHi : Γ ⊢[PRAAx] le A (unit (two*succ u)))
    (bLo : Γ ⊢[PRAAx] le (unit (two*v)) B) (bHi : Γ ⊢[PRAAx] le B (unit (two*succ v)))
    (huv : Γ ⊢[PRAAx] le u v) (clock : Γ ⊢[PRAAx] le (two*v) p) :
    Γ ⊢[PRAAx] distanceBounded (weightedPrefix B d K p a b tpos tneg den)
      (weightedPrefix A d K p a b tpos tneg den) (num 4*cost d R) (unit u) := by
  let s := monus v u
  have hU := unit_positive (Γ := Γ) u
  have h2 := mul_le_mul_left two huv
  have e : Γ ⊢[PRAAx] v ≐ u+s := eq_add_of_le huv
  have clock' := le_congr (congrMul (.eqRefl _) e) (.eqRefl _) clock
  have hRs' := le_trans hRs (GaussianExponentialReference.unit_monotone h2)
  have nearA := partial_band A d K p a b tpos tneg den R u hp odd hb hab hden hR hRs aLo aHi (le_trans h2 clock)
  have nearB := distance_radius_mono_den hU (GaussianExponentialReference.unit_monotone huv)
    (partial_band B d K p a b tpos tneg den R v hp odd hb hab hden hR hRs' bLo bHi clock)
  have mid := dyadic_distance d K p a b tpos tneg den R u s hp odd hb hab hden hR hRs clock'
  have eMid := prefix_index d K p a b tpos tneg den
    (congrAp2 powF (congrMul (.eqRefl two) e.eqSymm) (.eqRefl two))
  have chain := distance_triangle_same _ _ _ _ _ _ hU
    (distance_triangle_same _ _ _ _ _ _ hU nearB
      (distance_congr eMid (.eqRefl _) (.eqRefl _) (.eqRefl _) mid))
    (distance_symmetric _ _ _ _ hU nearA)
  exact distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _) chain

#print axioms arbitrary_cutoff_distance

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOrdinaryDirichletCofinal
