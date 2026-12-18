import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.SpreadSingularPairing
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadDualProduct

/-! At a fixed group element g and dual matrix X, move
conjugation across the trace pairing. The product of the two
rational phases becomes a sum of p−1 comparisons, each using
the same nonzero scalar at all split places. -/

set_option autoImplicit false
set_option maxHeartbeats 440000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit

open_ipra exports
open SpreadSingular
open SpreadKrylov (args)
open LeanProofs.IPRA.Analysis.GaussianRationalNaturalScale (natScale_congr)
open LeanProofs.IPRA.Analysis.GaussianRationalSyntheticDivision (qmul_congr)
open LeanProofs.IPRA.Analysis.GaussianRationalPermutationSum
  (contract subst_contract boundedRange inverseLaw subst_boundedRange subst_inverseLaw)
open LeanProofs.IPRA.Analysis
open GaussianRationalFiniteSum (sum)
open GaussianRationalHorner (qmul)
open GaussianRationalConjugation (point)
open GaussianRationalNaturalScale (natScale)
open SpreadClassMass (unitPhase subst_unitPhase comparisons dual_product unit_real)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def dualKey (p N s a x u : PTm n) := pairT (pairT (args p N a x) s) u

def scalarRow : PTm 2 :=
  let k := fstT (fstT (var 1))
  let p := fstT (fstT k)
  let N := sndT (fstT k)
  let s := sndT (fstT (var 1))
  let a := fstT (sndT k)
  let x := sndT (sndT k)
  unitPhase p (tracePair p N s x a) (rem (sndT (var 1) * succ (var 0)) p)

ipra_subst dualKey

theorem scalar_at (p N s a x u j : PTm n) :
    Γ ⊢[PRAAx] inst2 scalarRow j (dualKey p N s a x u) ≐
      unitPhase p (tracePair p N s x a) (rem (u * succ j) p) := by
  unfold dualKey args
  ipra_eval [scalarRow,subst_unitPhase,subst_tracePair]

theorem scalar_total (p N s a x u : PTm n) (hp : Γ ⊢[PRAAx] Primes.prime p)
    (hu : Γ ⊢[PRAAx] lt u p) :
    Γ ⊢[PRAAx] sum scalarRow (pred p) (dualKey p N s a x u) ≐
      natScale (pred p) (qmul (point (unitPhase p zero u)) (unitPhase p zero (tracePair p N s x a))) := by
  refine Prf.eqTrans ?_ (natScale_congr (.eqRefl _) (qmul_congr (unit_real p zero u hp.andE₁).eqSymm (.eqRefl _)))
  refine dual_product scalarRow p u (tracePair p N s x a) _ hp hu (pair_lt _ _ _ _ _ hp.andE₁) ?_
  unfold comparisons
  ipra_enter [_hj] using [subst_dualKey,subst_tracePair,subst_unitPhase]
  exact scalar_at _ _ _ _ _ _ _

theorem dual_entry (p N s a x u g : PTm n) (f : Γ ⊢[PRAAx] field p N)
    (hu : Γ ⊢[PRAAx] lt u p) :
    let b := reciprocal p N s g
    let moved := twoSided p N s b g x
    let v := tracePair p N s x (twoSided p N s g b a)
    Γ ⊢[PRAAx] sum scalarRow (pred p) (dualKey p N s a moved u) ≐
      natScale (pred p) (qmul (point (unitPhase p zero u)) (unitPhase p zero v)) := by
  intro b moved v
  refine (scalar_total p N s a moved u f.andE₂.andE₂ hu).eqTrans ?_
  refine natScale_congr (.eqRefl _) (qmul_congr (.eqRefl _) ?_)
  unfold v moved
  ipra_rw [transfer p N s g b x a f.andE₁ f.andE₂.andE₁] using [subst_unitPhase]

#print axioms scalar_at
#print axioms scalar_total
#print axioms dual_entry

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit
