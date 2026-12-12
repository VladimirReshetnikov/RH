import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourTubeMarks
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourRealShares
import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Tables.RetainedCharacterCardinality
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.SlackRemoval.RationalClosure

/-! Read the integer near order and the normalization of the
signed weights at the ordinary contour parameters. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourTailParameters

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open GaussianCoefficientNameBounds (unit)
open GaussianDominantPairAlgebra (radiusPoint)
open GaussianRationalReciprocal (reciprocal)
open GeneratedExponentTables (count)
open RHContourTubeMarks (C E)
open StandardGaussianFiniteFolds (naturalPoint)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def order (T : PTm n) := pred (num 8*(two*(two*(two*T))))

theorem exponents (T : PTm n) (hT : Γ ⊢[PRAAx] le one T) :
    Γ ⊢[PRAAx] (monus (E T) (C T) ≐ order T) ⋏ (E T ≐ succ (order T+succ (order T))) := by
  let m := num 8*(two*(two*(two*T)))
  have split : Γ ⊢[PRAAx] E T ≐ m+m := by unfold E m; ipra_ring
  have prev : Γ ⊢[PRAAx] m ≐ succ (order T) :=
    Common.pos_of_one_le (by ipra_pos with [hT] using [m])
  ipra_split
  · have add : Γ ⊢[PRAAx] E T ≐ order T+C T := by
      change Γ ⊢[PRAAx] E T ≐ order T+(m+one)
      ipra_rw [split,prev]
      ipra_ring
    ipra_rw [add,add_monus]
  · ipra_rw [split,prev]
    ipra_ring

theorem normalization (q : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] reciprocal (naturalPoint (succ (count q))) ≐ radiusPoint one (phi q) := by
  ipra_rw [RHContourRealShares.natural_reciprocal,RetainedCharacterCardinality.augmented_count_eq_totient q hq]

def precision (L : PTm n) := num 11+L

theorem allowance (L : PTm n) :
    Γ ⊢[PRAAx] le (num 11*unit L) (two*unit (precision L)) := by
  have enough := RationalClosure.succ_le_two_pow (Γ := Γ) (num 11 : PTm n)
  unfold precision unit
  ipra_rw [pw_add]
  ipra_le! with [mul_le_mul_right (pw two L) enough]

#print axioms exponents
#print axioms normalization
#print axioms allowance

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourTailParameters
