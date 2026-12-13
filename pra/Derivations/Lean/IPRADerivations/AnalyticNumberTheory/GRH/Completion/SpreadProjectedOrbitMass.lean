import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadAggregateOrbitRaw

/-! The rational sum of all squared correlations bounds each cleared mass. A unitary action is one way to pay this sum from the single reference panel. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadProjectedOrbit

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalMetric (comparison_of_cleared comparison_to_cleared)
open RationalIntegerNormalization (normalize_preserves_value)
open RationalArgmin (rationalLE transitive)
open SpreadGramEntries (Coordinates)
open SpreadGramExchange (mass)
open SpreadGreedyStack (target)
open SpreadTranslatedTable (panel)
open SpreadTranslatedArray (coordinates cost funded all_blocks)
open SpreadTranslatedMoment (fourth limit budget)
open SpreadTranslatedUnitary (recorded action)
open SpreadAggregateOrbit (raw total cleared)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem fourth_pos (R : PTm n) (h : Γ ⊢[PRAAx] le one R) :
    Γ ⊢[PRAAx] le one (fourth R) :=
  Common.one_le_mul _ _ (Common.one_le_mul _ _ h h) (Common.one_le_mul _ _ h h)

theorem of_raw (T : PTm 3) (G v d y A H c : PTm n)
    (hG : Γ ⊢[PRAAx] succ (fstT y) ≐ G) (tv : Γ ⊢[PRAAx] target y ≐ v)
    (td : Γ ⊢[PRAAx] fstT (sndT y) ≐ d) (hd : Γ ⊢[PRAAx] le one d)
    (hv : Γ ⊢[PRAAx] le one v) (a : Γ ⊢[PRAAx] raw T G v d y A H) :
    let R := cost T G v d y
    Γ ⊢[PRAAx] le (v*mass (coordinates T) true (G*d) v (pairT c y)) (G*limit G d A (R*R*H)) := by
  intro R
  have hr := funded (Γ := Γ) T G v d y
  have e := cleared _ T G v d _ y _ hr (all_blocks T G v d y hG tv td c)
    (le_congr (.eqRefl _) hG (Common.one_le_succ _)) hd
  have b := comparison_to_cleared _ _ _ (G*limit G d A H) _ v
    e (normalize_preserves_value _ _ hv) a
  refine le_congr (.eqRefl _) ?_ b
  unfold R limit fourth
  ipra_ring

theorem of_action (X : Coordinates) (S : PTm 3) (p inv U : PTm 2)
    (G M d y R A H v : PTm n)
    (rows : Γ ⊢[PRAAx] recorded X S G M d y R)
    (act : Γ ⊢[PRAAx] action S p inv U G M d y)
    (hd : Γ ⊢[PRAAx] le one d) (hv : Γ ⊢[PRAAx] le one v)
    (pay : Γ ⊢[PRAAx] budget S G M d y A H v) :
    Γ ⊢[PRAAx] rationalLE (total S G M d y)
      (RationalIntegerNormalization.normalize (ZT.ofNat (G*limit G d A H)) v) := by
  have eq := SpreadTranslatedUnitary.orbit X S p inv U G M d y R rows act
  unfold recorded at rows
  ipra_rcases rows as ⟨hg,hm,hw,hr,all⟩
  have cap := comparison_to_cleared _ _ _ (limit G d A H) _ v
    (SpreadTranslatedMoment.cleared X S G M d y R hg hm hw hr all hd)
    (normalize_preserves_value _ _ hv) pay
  refine comparison_of_cleared _ _ _ (G*limit G d A H) _ v (fourth_pos _ hr) hv
    (cleared X S G M d _ y R hr all (le_congr (.eqRefl _) hg (Common.one_le_succ _)) hd)
    (normalize_preserves_value _ _ hv) ?_
  ipra_rw [eq]
  exact le_congr (by ipra_ring) (by ipra_ring) (mul_le_mul_left G cap)

#print axioms fourth_pos
#print axioms of_raw
#print axioms of_action

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadProjectedOrbit
