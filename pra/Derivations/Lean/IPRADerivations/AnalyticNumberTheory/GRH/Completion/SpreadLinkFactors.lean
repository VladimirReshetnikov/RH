import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadLinkChosenPrime

/-! Bounds for the two ratios used in the mass and degree estimates.
W is an arbitrary positive denominator for the root discriminant.
All later observations of π retain the same upper bound. -/

set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadLinkFactors

open_ipra
open SpreadLinkRoot (weights root root_bound)
open FinalLevelPiBracket (piDen piNum size_bounds later_grid_bounds)
open FinalLevelRationalCutoff (round_down_bounds)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (fact_pos)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def numerator (D f W j : PTm n) := root D f W*piDen j

def denominator (W j : PTm n) := W*(two*piNum j)

theorem root_interval (D f W b : PTm n)
    (hf : Γ ⊢[PRAAx] le one f) (hd : Γ ⊢[PRAAx] le one D)
    (cap : Γ ⊢[PRAAx] le D (pw b (two*f))) :
    Γ ⊢[PRAAx] le W (root D f W) ⋏ le (root D f W) (b*W) := by
  let T := two*f
  have ht := Common.one_le_mul _ _ Common.one_le_two hf
  have hi := le_trans (root_bound D f W hf) (mul_le_mul_right (pw W T) cap)
  refine .andI ?_ (PowerTactics.pt_le_of_pw_le_pw ht
    (le_congr (.eqRefl _) (pw_mul_bases b W T).eqSymm hi))
  have next := (round_down_bounds (D*pw W T) one T (le_refl _) ht).andE₂
  refine .orE (lt_or_le (root D f W) W) ?_ Prf.hyp0
  exact le_lt_absurd _ (Common.mul_le_mul hd.wk (pw_le_pw T Prf.hyp0)) next.wk

theorem ratio (D f W b p j : PTm n)
    (hf : Γ ⊢[PRAAx] le one f) (hd : Γ ⊢[PRAAx] le one D)
    (cap : Γ ⊢[PRAAx] le D (pw b (two*f))) (hw : Γ ⊢[PRAAx] le one W)
    (hp : Γ ⊢[PRAAx] le one p) (later : Γ ⊢[PRAAx] le p j) :
    Γ ⊢[PRAAx] le one (numerator D f W j) ⋏ le one (denominator W j) ⋏
      le (numerator D f W j) (b*denominator W j) := by
  ipra_rcases root_interval D f W b hf hd cap as ⟨lo,hi⟩
  ipra_rcases size_bounds p hp as ⟨pos,n,_⟩
  have den : Γ ⊢[PRAAx] le one (piDen j) := Common.one_le_of_pos (fact_pos _)
  have twice : Γ ⊢[PRAAx] le (piDen j) (two*piNum j) := by
    apply Common.mul_cancel_le pos
    exact le_trans (mul_le_mul_right _ (le_trans
      (le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right _ Common.one_le_two)) n))
      (later_grid_bounds p j later).andE₁
  exact .andI (Common.one_le_mul _ _ (le_trans hw lo) den)
    (.andI (Common.one_le_mul _ _ hw (le_trans den twice))
      (le_congr (.eqRefl _) (mul_assoc _ _ _) (Common.mul_le_mul hi twice)))

theorem weight (b w u f : PTm n)
    (wb : Γ ⊢[PRAAx] le w b) (uf : Γ ⊢[PRAAx] le u f) :
    Γ ⊢[PRAAx] le (weights b w u f) (pw b f*one) := by
  have e := (pw_add (Γ := Γ) b u (monus f u)).eqSymm.eqTrans
    (congrAp2 powF (eq_add_of_le uf).eqSymm (.eqRefl _))
  exact le_congr (.eqRefl _) (e.eqTrans (Common.mul_one_right _).eqSymm)
    (mul_le_mul_left _ (pw_le_pw _ wb))

#print axioms ratio
#print axioms weight

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadLinkFactors
