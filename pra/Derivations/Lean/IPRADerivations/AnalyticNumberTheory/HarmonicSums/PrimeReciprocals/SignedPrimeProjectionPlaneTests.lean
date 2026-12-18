import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeProjectionPlaneWindow
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeIntegerPrice

/-! # Uniform inverse-height tests for the repeated rational line

The common integer that realizes all the maximal local charges is also
a valid global denominator for the entire family. The pair tests need
only the unit multipliers, independently of the mesh and test weights. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight.Projection

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalSyntheticBounds (natCode)
open GRH.SignedGammaWindowSelection.Grid (scalarAt)
open PrimePowerDyadic (mixed subst_mixed)
open RationalArithmetic (multiply)

variable {Γ : List (Fm PTm 1)} {a b t : PTm 1}

private theorem index_one (m : PTm 1) (ht : Γ ⊢[PRAAx] le one t) :
    indexed Γ m ⊢[PRAAx] le one (atIndex t) := by
  simpa only [atIndex,scalarAt,subst_le,one,PTm.subst_succ,PTm.subst_zero] using at_index m ht

theorem repeated_tests (s : Scale) (m L k u : PTm 1)
    (ha : Γ ⊢[PRAAx] le one a) (hb : Γ ⊢[PRAAx] le one b)
    (ht : Γ ⊢[PRAAx] le one t) :
    let Q := mixed s.N a b L k u s.c
    Γ ⊢[PRAAx] (repeatedPlane Q t).tests m s.N Q := by
  intro Q
  have ai := index_one m ha
  have bi := index_one m hb
  have ti := index_one m ht
  have caps := repeated_capped s.N L k u s.c ai bi ti
  let A := repeatedPlane Q t
  have op : indexed Γ m ⊢[PRAAx] A.operators s.index.N (atIndex Q) A.optimalEntry zero := by
    simp only [Q,atIndex,scalarAt,subst_mixed]
    exact operators_of_capped ai bi caps
  exact tests_of_operators op (repeated_pairs s.index Q zero zero ti)

theorem repeated_units (s : Scale) (m Q S H : PTm 1) (f : PTm 2)
    (hn : Γ ⊢[PRAAx] lt one s.N) (ht : Γ ⊢[PRAAx] le one t) :
    indexed Γ m ⊢[PRAAx] binaryPrice s.index (multiply (natCode one) (natCode one)) H ⋏
      pairedTests s.index (repeatedPlane Q t) (natCode (repeatTerm t)) f
        (natCode one) (natCode one) S := by
  have range : indexed Γ m ⊢[PRAAx] lt one s.index.N := by
    simpa only [Scale.index,atIndex,scalarAt,subst_lt,one,PTm.subst_succ,PTm.subst_zero]
      using at_index m hn
  exact .andI (binary_units H range) (repeated_pairs _ Q S f (index_one m ht))

#print axioms repeated_tests
#print axioms repeated_units

end LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight.Projection
