import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborWidth
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadLinkReserve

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
open SpreadNeighborDenominator (at_class common_positive)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem class_exists {A : Program} {x : PTm n} (h : Γ ⊢[PRAAx] A.level x)
    (a : Γ ⊢[PRAAx] le one (inst1 A.counts x)) :
    Γ ⊢[PRAAx] le one (inst1 A.install.counts x) := by
  change Γ ⊢[PRAAx] le one (inst1 A.compact.counts x)
  rw [count_at]
  exact le_trans (Common.one_le_succ _) (represented (t := zero) h a).andE₁

theorem total_positive {A : Program} {x i : PTm n} (h : Γ ⊢[PRAAx] A.frames x)
    (hi : Γ ⊢[PRAAx] lt i (inst1 A.height x))
    (a : Γ ⊢[PRAAx] le one (inst1 A.counts (pairT i x))) :
    Γ ⊢[PRAAx] le one (inst2 A.install.total i x) := by
  have b : Γ ⊢[PRAAx] A.level (pairT i x) := by
    ipra_elim h at i with [hi] using [subst_level]
  have c : Γ ⊢[PRAAx] A.install.frames x := compact_frames h
  have t : Γ ⊢[PRAAx] lt zero (inst1 A.install.counts (pairT i x)) := class_exists b a
  have e := (at_class (paid c hi) t).andE₂
  have z := common_positive (valid_of_frames c)
  rw [total_at]
  exact le_trans (OrderTactics.one_le_of_mul_left (le_congr (.eqRefl _) e.eqSymm z)) (term_le_sum _ t)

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

#print axioms total_positive
#print axioms rescale
#print axioms cleared

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborRankWeights.Program
