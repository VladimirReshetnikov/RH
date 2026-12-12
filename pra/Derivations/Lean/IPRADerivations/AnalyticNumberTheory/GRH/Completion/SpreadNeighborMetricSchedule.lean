import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborCapLengths

/-! Each raw slot contributes the actual two diagonal costs and
the numerator of its zeroth shell target. Consequently the same
cutoff pays for the classifying isometries and the vector search.
The recursion uses the size of the generated trace family. -/

set_option autoImplicit false
set_option maxHeartbeats 135000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborMetricProgram.Chart

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPositiveRealArithmetic (positive numerator)
open GaussianRationalMetric (qsub)
open GaussianRationalNaturalScale (naturalPoint)
open SpreadNeighborTraceFamily (Family)
open SpreadNeighborRankWeights (Program)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def price (V : PTm 2) (t i x : PTm n) :=
  numerator (fstT (inst2 V zero (pairT t (pairT i x))))

def tariff (K : Chart) (Z : Family) (V : PTm 2) : PTm 2 :=
  let t := var 0
  let i := fstT (var 1)
  let x := sndT (var 1)
  K.charge Z t i x + price V t i x

def schedule (K : Chart) (Z : Family) (A : Program) (seed : PTm 1) :=
  (A.withFamily Z.generated).funded (K.tariff Z A.params.targets) seed

ipra_subst price [numerator,RationalSupMetric.numeratorOf,ZT.subst]

theorem tariff_at (K : Chart) (Z : Family) (V : PTm 2) (t i x : PTm n) :
    Γ ⊢[PRAAx] inst2 (K.tariff Z V) t (pairT i x) ≐ K.charge Z t i x + price V t i x := by
  ipra_eval [tariff,subst_charge,subst_price]

theorem amount (K : Chart) (Z : Family) (A : Program) (seed : PTm 1) (t i x : PTm n) :
    let B := (K.schedule Z A seed).sized seed
    let y := pairT i x
    (Γ ⊢[PRAAx] lt t (inst1 B.counts y)) →
    (Γ ⊢[PRAAx] le (K.charge Z t i x + price A.params.targets t i x) (inst1 B.params.limit y)) := by
  intro B y ht
  have p := (A.withFamily Z.generated).charge_paid (K.tariff Z A.params.targets) seed t i x ht
  exact le_trans (le_congr (K.tariff_at Z _ t i x) (.eqRefl _) (le_add_left _ _)) p

theorem shell_price (K : Chart) (Z : Family) (A : Program) (seed : PTm 1) (t i x : PTm n) :
    let B := (K.schedule Z A seed).sized seed
    let y := pairT i x
    let q := inst2 B.params.targets zero (pairT t y)
    (Γ ⊢[PRAAx] lt t (inst1 B.counts y)) →
    (Γ ⊢[PRAAx] positive q) →
    (Γ ⊢[PRAAx] positive (qsub (naturalPoint (inst1 B.params.limit y)) q)) := by
  intro B y q ht h
  exact SpreadNeighborGramPrice.upper h (le_trans (le_add_left _ _) (K.amount Z A seed t i x ht))

#print axioms amount
#print axioms shell_price

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborMetricProgram.Chart
