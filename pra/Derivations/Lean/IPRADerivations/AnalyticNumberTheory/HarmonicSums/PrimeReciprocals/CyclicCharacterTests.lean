import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.CyclicCharacterReader

/-! # The split-place test for a projected cyclic character

Given a character on the source labels, the remaining check is an
ordinary equality of its values at the unit places. The cyclic target
distinguishes p^k from zero modulo p^(k+1). -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.AnalyticNumberTheory.DescendingPrimeFactors.CyclicCharacter

open_ipra
open LeanProofs.IPRA.Analysis.RationalBoundedInputs (PairLabels capacity readerOp store)
open LeanProofs.IPRA.Analysis.RationalMetricGraph (TraceOrder)
open LeanProofs.IPRA.Analysis.RationalMetricGraph.TraceOrder (RowGenerator)
open LeanProofs.IPRA.Foundations.BoundedClasses (graphCovered)
open LeanProofs.IPRA.Foundations.GeneratedModels (of_derivation theory)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.SumLabelFold (preservesAdd subst_preservesAdd)
open ModularArithmetic (representative)
open Primes (prime)
open Voronoi (SplitFamily placeData placeReader primeZeros)

variable {D : PRAModel} {x : D.V} {M p k y R v c : PTm 1} {A : TraceOrder 1} {G : RowGenerator 1}
  {f χ : PTm 2} {g : PTm 3} {L : PTm 1 → PTm 1 → PTm 1 → Prop}

private theorem covered {o r z : PTm 1} (y : PTm 1) (hr : le one R ∈ theory D x)
    (small : lt r R ∈ theory D x) (hz : (z ≐ r) ∈ theory D x) :
    graphCovered D x residues R (pairT o (pairT y R)) z r := by
  apply graphCovered_of_on_graph residues small
  ipra_derive [hr,small,hz]
  exact ipra_chain [hz,← (Division.div_mod_of_lt (Common.pos_of_one_le hr) small).andE₂,
    ← cyclicLabelMap_at r zero R,← residues_at r o y R]

private theorem additive {o : PTm 1} (y : PTm 1) (hr : le one R ∈ theory D x)
    (ho : (o ≐ zero) ∈ theory D x) :
    preservesAdd residues (readerOp completion) (pairT o (pairT y R)) ∈ theory D x := by
  ipra_derive [hr,ho]
  ipra_rw [ho] using [subst_preservesAdd,subst_pairT]
  exact preserves y hr

theorem primeZeros_of_character (family : SplitFamily D x M A G) (hM : le two M ∈ theory D x)
    (F : ZB) (labels : PairLabels D x A.E A.a A.dim (capacity A.dim one) f g y L)
    (hp : prime p ∈ theory D x) (hom : compatible D x L g χ y (pw p (succ k)))
    (unit : (inst2 f (store A.dim (capacity A.dim one) one A.a) y ≐ zero) ∈ theory D x)
    (zeroχ : (inst2 χ zero y ≐ zero) ∈ theory D x)
    (values : ∀ i : PTm 1, lt i M ∈ theory D x → (gcd i M ≐ one) ∈ theory D x →
      (inst2 χ (inst2 (placeReader f) i
        (placeData (canonicalSplitPrime M A) (canonicalSplitQuotient M A) G.T A.dim
          A.E (capacity A.dim one) y)) y ≐ rem (representative (pw p (succ k)) (F.val i v))
          (pw p (succ k))) ∈ theory D x) :
    primeZeros F (canonicalSplitPrime M A) (canonicalSplitQuotient M A) M
      (pw p (succ k)) c v ∈ theory D x := by
  let R := pw p (succ k)
  let a := store A.dim (capacity A.dim one) one A.a
  let o := inst2 (projected f χ) a (pairT y R)
  let w := pairT o (pairT y R)
  have hr : le one R ∈ theory D x :=
    ipra_fact [hp] => pw_one_le (le_trans Common.one_le_two hp.andE₁) (succ k)
  have ho : (o ≐ zero) ∈ theory D x := by
    ipra_derive [unit,zeroχ]
    exact ipra_chain [projected_at f χ a y R,congrInst2 χ unit (.eqRefl y),zeroχ]
  have origin : (inst2 residues zero w ≐ zero) ∈ theory D x :=
    of_derivation .nil ((residues_at zero o y R).eqTrans (cyclicLabelMap_origin R))
  have period : (inst2 residues R w ≐ inst2 residues zero w) ∈ theory D x :=
    of_derivation .nil (ipra_chain [residues_at R o y R,cyclicLabelMap_period zero R,
      ← residues_at zero o y R])
  have small : lt (pw p k) R ∈ theory D x := ipra_fact [hp] => pw_lt_pw_succ hp.andE₁
  have miss : neg (pw p k ≐ inst2 residues zero w) ∈ theory D x := by
    ipra_derive [hp,origin]
    have pos := pw_one_le (le_trans Common.one_le_two hp.andE₁) k
    exact .impI ((OrderTactics.ne_zero_of_one_le pos).wk.impE (Prf.hyp0.eqTrans origin.wk))
  refine splitFamily_primeZeros_of_graphCovers family hM F (pairLabels labels hom) hp
    (ipra_fact [origin,ho] => origin.eqTrans ho.eqSymm) (additive y hr ho) period
    (of_derivation .nil (dvd_refl (pw p k)))
    (covered y hr small (of_derivation .nil (.eqRefl _))) miss ?_
  intro i hi hg
  have value := values i hi hg
  apply covered y hr
  · exact ipra_fact [hr] => (div_mod_at (x := representative R (F.val i v)) (Common.pos_of_one_le hr)).andE₂
  · ipra_derive [value]
    exact (place_at f χ _ _ _ _ _ _ y R i).eqTrans value

#print axioms primeZeros_of_character

end LeanProofs.IPRA.AnalyticNumberTheory.DescendingPrimeFactors.CyclicCharacter
