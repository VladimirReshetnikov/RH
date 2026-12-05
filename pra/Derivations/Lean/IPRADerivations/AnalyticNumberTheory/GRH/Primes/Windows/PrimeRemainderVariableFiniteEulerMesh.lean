import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderVariableFiniteEulerName
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderLocalMeshOperands

/-! A single retained Euler stage pays all variable strict-right samples
on the finite physical mesh. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderVariableFiniteEulerMesh

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit)
open GaussianExponentialReference (unit_monotone)
open GaussianRootSchedule (binaryLength binary_length_correct)
open GaussianRationalMetric (distanceBounded)
open PrimeRemainderCenterName (source)
open PrimeRemainderEulerMeanRows (strictRightEulerMean)
open PrimeRemainderLocalMeshOperands
  (meshBase meshIncrement mesh_base_positive mesh_increment_positive subst_meshBase subst_meshIncrement)
open PrimeRemainderVariableFiniteEuler (observedMean)
open PrimeRemainderVariableFiniteEulerName
  (meanPrecision subst_meanPrecision realRootClock floors_at_later_clocks observed_against_named_mean_paid)
open PrincipalRightVaryingMomentName (nameF input momentClock momentCutoff)
open RetainedMobiusRightStripLower (denominatorLinear)
open RetainedVaryingEulerLogRecurrence (namedClock namedCutoff)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def precisionSchema : PTm 7 :=
  meanPrecision (var 1) (var 2) (var 3) (meshBase (var 4) (var 6))
    (meshIncrement (var 4) (var 5) (var 6) (var 0))

private def precisionBody : PTm 2 :=
  Syn.subst (Matrix.vecCons (var 0) (pairVectorField 5 (var 1))) precisionSchema

private def precisionData (r q d a g S : PTm n) : PTm n := pairVector 5 ![r,q,d,a,g,S]

/-- The natural sum pays every node's finite projection error. The extra
stage pays the bound for the retained quotient at the common denominator. -/
def meshPrecision (r q d a g S N : PTm n) : PTm n :=
  binaryLength (two*denominatorLinear (meshBase a S))+
    ap2 (sumF precisionBody) N (precisionData r q d a g S)

private theorem precision_at (r q d a g S j : PTm n) :
    Γ ⊢[PRAAx] inst2 precisionBody j (precisionData r q d a g S) ≐
      meanPrecision r q d (meshBase a S) (meshIncrement a g S j) := by
  have read := subst_pairVector_eq (Γ := Γ) precisionSchema j ![r,q,d,a,g,S]
  change Γ ⊢[PRAAx] inst2 precisionBody j (precisionData r q d a g S) ≐
    Syn.subst ![j,r,q,d,a,g,S] precisionSchema at read
  simpa [precisionSchema,subst_meanPrecision,subst_meshBase,subst_meshIncrement] using read

theorem paid_at_node (r q d a g S N j s : PTm n) (hj : Γ ⊢[PRAAx] lt j N)
    (hs : Γ ⊢[PRAAx] le (meshPrecision r q d a g S N) s) :
    Γ ⊢[PRAAx] le (meanPrecision r q d (meshBase a S) (meshIncrement a g S j)) s := by
  have cap := le_congr (precision_at r q d a g S j) (.eqRefl _) (term_le_sum precisionBody hj)
  exact le_trans cap (le_trans (le_add_left _ _) hs)

theorem quotient_paid_at_mesh (r q d a g S N s : PTm n)
    (hs : Γ ⊢[PRAAx] le (meshPrecision r q d a g S N) s) :
    Γ ⊢[PRAAx] le (two*denominatorLinear (meshBase a S)) (unit s) :=
  le_trans (binary_length_correct _).andE₁ (unit_monotone (le_trans (le_add_right _ _) hs))

/-- The common cutoff uses the weaker lower bound given by the shared denominator. -/
def finiteCutoff (s b : PTm n) : PTm n := namedCutoff s b zero+momentCutoff s b zero

/-- A common logarithm clock suffices at any later finite cutoff. -/
def logClock (s b X : PTm n) : PTm n := namedClock s X b zero+momentClock s b zero

/-- At a common retained stage and cutoff, each physical vertex has the
same dyadic error bound against the named Euler mean at that vertex. -/
theorem observation_against_name_at_mesh (r q d a g S N j X floor p s t : PTm n)
    (hq : Γ ⊢[PRAAx] source q d) (ha : Γ ⊢[PRAAx] le one a)
    (hg : Γ ⊢[PRAAx] le one g) (hS : Γ ⊢[PRAAx] le one S) (hj : Γ ⊢[PRAAx] lt j N)
    (hs : Γ ⊢[PRAAx] le (meshPrecision r q d a g S N) s)
    (hX : Γ ⊢[PRAAx] le (finiteCutoff s (meshBase a S)) X)
    (hf : Γ ⊢[PRAAx] le (momentClock s (meshBase a S) zero) floor)
    (hp : Γ ⊢[PRAAx] le (logClock s (meshBase a S) X) p) (ht : Γ ⊢[PRAAx] le s t) :
    let b := meshBase a S
    let m := meshIncrement a g S j
    let K := realRootClock X floor p b m
    let E := ap2 nameF t (input q (b+m) b zero zero b zero)
    Γ ⊢[PRAAx] distanceBounded (observedMean q d (p+num 552) p K b m X)
      (strictRightEulerMean s q d b m E) one (unit r) := by
  intro b m K E
  have hB := mesh_base_positive a S ha hS
  have hM := mesh_increment_positive a g S j hg hS
  have hGap : Γ ⊢[PRAAx] lt b (b+m) :=
    le_congr (succ_eq_add_one b).eqSymm (.eqRefl _) (add_le_add_left b hM)
  have hFloors := floors_at_later_clocks b m X floor p s t
    (le_trans (le_add_right _ _) hX) (le_trans (le_add_right _ _) hp)
    (quotient_paid_at_mesh r q d a g S N s hs)
    (le_trans (le_add_left _ _) hX) (le_trans (le_add_left _ _) hp) hf ht
  exact observed_against_named_mean_paid q d b m X floor p r s t hq hB hGap
    (paid_at_node r q d a g S N j s hj hs) hFloors

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderVariableFiniteEulerMesh
