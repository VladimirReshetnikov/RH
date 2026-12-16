import IPRADerivations.Combinatorics.WeightedTests.SpreadLinkReserve

/-! The dimension comparison needs an integral upper numerator.
Multiply the two rank masses and their common denominator by the
factorial product in the degree formula. This keeps both mass ratios
exact, including when the degree envelope would be nonintegral. -/

set_option autoImplicit false
set_option maxHeartbeats 370000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborRankWeights.Program

open_ipra
open SpreadBesselFactorials (series)
open SpreadBesselDegree (product)
open SpreadLinkRatio (volume lifts source)
open SpreadLinkReserve (reserve)
open SpreadLinkFilling (sizes)
open SpreadLinkConditions (masses)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def factorials (k f ρ : PTm n) := pw (series (pred k) (lifts ρ)) f
def numerator (b w H u k f ρ J : PTm n) := J*product k (lifts ρ) b w H u f
def cardinalities (G d L k N f ρ B C X Y W : PTm n) :=
  le one C ⋏ le (B*SpreadLinkRatio.source N k f C X) (d*W) ⋏
    le (L*(W*factorials k f ρ)) (G*Y)

ipra_subst factorials [SpreadBesselFactorials.subst_series,SpreadLinkRatio.subst_lifts]
ipra_subst numerator [SpreadBesselDegree.subst_product,SpreadLinkRatio.subst_lifts]
ipra_subst cardinalities [SpreadLinkRatio.subst_source,subst_factorials]

theorem payment (k f ρ : PTm n) : Γ ⊢[PRAAx] le one (factorials k f ρ) :=
  pw_one_le (SpreadBesselFactorials.positive _ _) _

theorem rescale (b k f ρ w u H P Q X J : PTm n) (hj : Γ ⊢[PRAAx] le one J)
    (v : Γ ⊢[PRAAx] volume P Q k f ρ (X*reserve f (lifts ρ)) J (series k (pred (lifts ρ)))) :
    let S := factorials k f ρ
    Γ ⊢[PRAAx] masses b k f ρ w u H P Q (X*S*reserve f (lifts ρ))
      (numerator b w H u k f ρ J) (J*S) := by
  intro S
  refine .andI (Common.one_le_mul _ _ hj (payment _ _ _)) (.andI ?_ ?_)
  · dsimp only [volume] at v ⊢
    exact le_congr (by ipra_ring) (by ipra_ring) (mul_le_mul_right S v)
  · dsimp only [S,numerator,SpreadBesselDegree.envelope,factorials]
    exact le_congr (.eqRefl _) (by ipra_ring) (le_refl _)

theorem cleared {G d L k N f ρ B C X Y W : PTm n} (hw : Γ ⊢[PRAAx] le one W)
    (h : Γ ⊢[PRAAx] cardinalities G d L k N f ρ B C X Y W) :
    Γ ⊢[PRAAx] sizes G d L k N f B C (X*factorials k f ρ) Y (W*factorials k f ρ) := by
  ipra_obtain ⟨hc,g,t⟩ := h
  refine .andI (Common.one_le_mul _ _ hw (payment _ _ _)) (.andI hc (.andI ?_ t))
  unfold SpreadLinkRatio.source at g ⊢
  exact le_congr (by ipra_ring) (by ipra_ring) (mul_le_mul_right (factorials k f ρ) g)

/-- Clear both ranks with one denominator. Only the final rank
needs a positive numerator to apply the reserved mass bound. -/
theorem dimension_of_totals {G d L b q r N k f ρ w u H P Q B C X J W : PTm n}
    (arith : Γ ⊢[PRAAx] SpreadLinkConditions.tests b q r N k f ρ w u H P Q)
    (hw : Γ ⊢[PRAAx] le one W) (hj : Γ ⊢[PRAAx] le one J)
    (v : Γ ⊢[PRAAx] volume P Q k f ρ (X*reserve f (lifts ρ)) J (series k (pred (lifts ρ))))
    (card : Γ ⊢[PRAAx] cardinalities G d L k N f ρ B C X (numerator b w H u k f ρ J) W) :
    let S := factorials k f ρ
    Γ ⊢[PRAAx] SpreadLinkRatio.dimensions G d L (SpreadLinkFilling.bessel q r k f ρ B)
      b (q*r) N k f ρ B C (X*S) (numerator b w H u k f ρ J) (W*S) :=
  SpreadLinkReserve.scale G d L b q r N k f ρ w u H P Q _ _ _ B C _ arith (cleared hw card)
    (rescale b k f ρ w u H P Q X J hj v)

#print axioms dimension_of_totals
#print axioms rescale
#print axioms cleared

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborRankWeights.Program
