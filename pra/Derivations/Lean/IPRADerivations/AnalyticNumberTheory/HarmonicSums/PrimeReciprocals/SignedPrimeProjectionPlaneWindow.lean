import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeOptimalAllowance
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeProjectionPlane

/-! # Realize the full mixed charge at every paired test

The same two-by-two metric works at every prime and row. Its first
entry is the common mixed integer. The prescribed test value is any
positive integer given by the outer parameter. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 23000

namespace LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight.Projection

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalSyntheticBounds (natCode subst_natCode)
open GRH.SignedGammaWindowSelection.Grid (scalarAt)
open PrimePowerDyadic (mixed mixed_pos mixed_value subst_mixed)
open RationalFactorialIntegral (value_natCode)
open ValuationMul (val_congr)

variable {Γ : List (Fm PTm 1)} {a b t : PTm 1}

def repeatedPlane (N t : PTm 1) := plane (repeatTerm N) (natCode (repeatTerm t))

private theorem indexed_mixed (N a b L k u c : PTm 1) :
    Syn.shift (atIndex (mixed N a b L k u c)) =
      mixed (Syn.shift (atIndex N)) (Syn.shift (atIndex a)) (Syn.shift (atIndex b))
        (Syn.shift (atIndex L)) (Syn.shift (atIndex k)) (Syn.shift (atIndex u))
        (Syn.shift (atIndex c)) := by
  simp only [Syn.shift,atIndex,scalarAt,subst_mixed]

theorem repeated_capped (N L k u c : PTm 1)
    (ha : Γ ⊢[PRAAx] le one (atIndex a))
    (hb : Γ ⊢[PRAAx] le one (atIndex b))
    (ht : Γ ⊢[PRAAx] le one (atIndex t)) :
    let A := repeatedPlane (mixed N a b L k u c) t
    Γ ⊢[PRAAx] A.cappedOperators (atIndex N) (atIndex a) (atIndex b) (atIndex L)
      (atIndex k) (atIndex u) (atIndex c) A.optimalEntry zero := by
  dsimp only [cappedOperators,optimalEntry,repeatedPlane]
  ipra_enter [hn,hp] with [ha,hb,ht]
  rw [plane_at]
  simp only [inst2,subst_natCode]
  let Δ := Primes.prime (var 0) :: lt (var 0) (Syn.shift (atIndex N)) :: Γ.map Fm.shift
  have e := repeat_index (mixed N a b L k u c) (Δ := Δ)
  rw [indexed_mixed] at e
  have pos := le_congr (.eqRefl _) e.eqSymm (mixed_pos _ _ _ _ _ _ _)
  have price := (val_congr _ e).eqTrans (mixed_value _ _ _ _ hp hn ha hb)
  have v := value_natCode _ _ hp (le_congr (.eqRefl _) (repeat_index t).eqSymm ht)
  exact plane_operator hp pos v.andE₁ (le_congr price.eqSymm (.eqRefl _) (le_refl _))

theorem repeated_pairs (s : Scale) (N S : PTm 1) (f : PTm 2)
    (ht : Γ ⊢[PRAAx] le one (atIndex t)) :
    Γ ⊢[PRAAx] pairedTests s (repeatedPlane N t) (natCode (repeatTerm t)) f
      (natCode one) (natCode one) S := by
  dsimp only [pairedTests,repeatedPlane]
  ipra_enter [_hn,hp] with [ht] using [subst_natCode]
  rw [plane_at]
  simp only [inst2,subst_natCode]
  have v := value_natCode _ _ hp (le_congr (.eqRefl _) (repeat_index t).eqSymm ht)
  exact plane_pairs _ _ _ _ hp v.andE₁ (le_refl one) (le_refl one)

#print axioms repeated_capped
#print axioms repeated_pairs

end LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight.Projection
