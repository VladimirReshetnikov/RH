import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalGroupedPairing
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalZeroPairing

/-! # Restrict matrix pair estimates to contributing labels

For a square both terms have the prescribed label. For a mixed
pair the second term has that label and the first either has a
different label or belongs to the full sum at label zero. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 8500

namespace LeanProofs.IPRA.Analysis.RationalMatrixFamilies

open_ipra
open RationalMatrixAlgebra (matEq_of_eq condVal_one condVal_zero)
open RationalBlockTriangular (zeroMat)
open RationalMetricTraceInequalities (hsInner hsInner_congr_matEq)
open GaussianRationalSyntheticBounds (natCode)
open RationalArithmetic (multiply)
open RationalAlgebra (multiply_congr)
open RationalArgmin (rationalLE rationalLE_congr)
open GaussianRationalFubini (row_entry)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def active (mixed : Bool) (a j : PTm n) :=
  if mixed then (j ≐ zero ⋎ neg (a ≐ j)) else (a ≐ j)

def factor (mixed : Bool) (tag X : PTm 2) :=
  if mixed then others tag X else kept tag X

theorem subst_active {m : ℕ} (σ : Fin n → PTm m) (mixed : Bool) (a j : PTm n) :
    (active mixed a j).subst σ = active mixed (Syn.subst σ a) (Syn.subst σ j) := by
  cases mixed <;> simp [active,Fm.subst,neg]

theorem factor_cases (mixed : Bool) (tag X : PTm 2) (i j s z x : PTm n) :
    let A := inst2 (factor mixed tag X) i (arguments j s z x)
    Γ ⊢[PRAAx] A ≐ zeroMat s s ⋎ (active mixed (inst2 tag i z) j ⋏ A ≐ inst2 X i x) := by
  intro A
  cases mixed
  · have row := row_entry (Γ := Γ) (masked tag X) j i (pairT s (pairT z x))
    ipra_rcases eq_or_ne (inst2 tag i z) j as hit | miss with [row]
    · exact .orI₂ (.andI hit (row.eqTrans (masked_hit X s x hit)))
    exact .orI₁ (row.eqTrans (masked_miss X s x miss))
  have e := others_at (Γ := Γ) tag X i j s z x
  ipra_rcases eq_or_ne j zero as eq | ne with [e]
  · exact .orI₂ (.andI (.orI₁ eq) (e.eqTrans (condVal_one (eqb_of_eq eq))))
  have rest := e.eqTrans (condVal_zero (eqb_of_ne ne))
  ipra_rcases eq_or_ne (inst2 tag i z) j as hit | miss with [rest]
  · exact .orI₁ (rest.eqTrans (condVal_one (eqb_of_eq hit)))
  exact .orI₂ (.andI (.orI₂ miss) (rest.eqTrans (condVal_zero (eqb_of_ne miss))))

theorem active_pair {mixed : Bool} {tag X : PTm 2} {G H i k j s z x r C : PTm n}
    (h : Γ ⊢[PRAAx] active mixed (inst2 tag i z) j ⟶ inst2 tag k z ≐ j ⟶
      rationalLE (multiply (natCode r) (hsInner G H (inst2 X i x) (inst2 X k x) s s)) (natCode C)) :
    let u := arguments j s z x
    Γ ⊢[PRAAx] rationalLE (multiply (natCode r)
      (inst3 (crossBody (factor mixed tag X) (kept tag X)) i k (crossData G H s u u))) (natCode C) := by
  intro u
  refine rationalLE_congr (multiply_congr (.eqRefl _) (cross_body_at _ _ _ _ _ _ _ _ _).eqSymm)
    (.eqRefl _) ?_
  ipra_rcases factor_cases mixed tag X i j s z x as off | left with [h]
  · exact bound_zero_left _ _ _ _ _ off
  ipra_rcases factor_cases false tag X k j s z x as off | right with [h,left]
  · exact bound_zero_right _ _ _ _ _ off
  have e := hsInner_congr_matEq (G₁ := G) (G₂ := H)
    (matEq_of_eq (M := s) (N := s) left.andE₂) (matEq_of_eq right.andE₂)
  exact rationalLE_congr (multiply_congr (.eqRefl _) e.eqSymm) (.eqRefl _)
    ((h.impE left.andE₁).impE right.andE₁)

#print axioms factor_cases
#print axioms active_pair

end LeanProofs.IPRA.Analysis.RationalMatrixFamilies
