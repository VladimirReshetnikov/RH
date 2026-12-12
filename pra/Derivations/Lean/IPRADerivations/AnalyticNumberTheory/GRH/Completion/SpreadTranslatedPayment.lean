import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadTranslatedMoment

/-! Pay the integer reference moment from a rational bound on the
actual Gaussian translates. With the unscaled hypothesis, the common
denominator is absorbed into the chosen height. -/

set_option autoImplicit false
set_option maxHeartbeats 300000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadTranslatedMoment

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalMetric (comparison_to_cleared)
open RationalIntegerNormalization (normalize normalize_preserves_value)
open RationalArgmin (rationalLE subst_rationalLE)
open SpreadGramEntries (Coordinates)
open SpreadGreedyStack (target)
open SpreadTranslatedTable (reference panel)
open SpreadTranslatedArray (coordinates cost funded all_blocks)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def limit (G d A H : PTm n) := G*d*d*A*(A+one)*H*H

def budget (T : PTm 3) (G L d y A H E : PTm n) :=
  rationalLE (moment T G L d y) (normalize (ZT.ofNat (limit G d A H)) E)

ipra_subst limit
ipra_subst budget [RationalIntegerNormalization.subst_normalize]

theorem paid (X : Coordinates) (T : PTm 3) (G L d y R A H : PTm n)
    (hG : Γ ⊢[PRAAx] succ (fstT y) ≐ G) (hL : Γ ⊢[PRAAx] target y ≐ L)
    (hd : Γ ⊢[PRAAx] fstT (sndT y) ≐ d) (hR : Γ ⊢[PRAAx] le one R)
    (ref : Γ ⊢[PRAAx] panel X T G L d (pairT zero y) y R)
    (hD : Γ ⊢[PRAAx] le one d) (hv : Γ ⊢[PRAAx] le one L)
    (h : Γ ⊢[PRAAx] budget T G L d y A H (L*fourth R)) :
    Γ ⊢[PRAAx] le (L*ap2 (sumF (reference X)) (d*(G*d)) y) (limit G d A H) := by
  have h2 := Common.one_le_mul _ _ hR hR
  have h4 : Γ ⊢[PRAAx] le one (fourth R) := Common.one_le_mul _ _ h2 h2
  have q := comparison_to_cleared _ _ _ (limit G d A H) _ (L*fourth R)
    (cleared _ _ _ _ _ _ _ hG hL hd hR ref hD)
    (normalize_preserves_value _ _ (Common.one_le_mul _ _ hv h4)) h
  apply Common.mul_cancel_le h4
  exact le_congr (by ipra_ring) (mul_comm _ _) q

theorem unscaled (T : PTm 3) (G L d y A H : PTm n)
    (hG : Γ ⊢[PRAAx] succ (fstT y) ≐ G) (hL : Γ ⊢[PRAAx] target y ≐ L)
    (hd : Γ ⊢[PRAAx] fstT (sndT y) ≐ d) (hD : Γ ⊢[PRAAx] le one d) (hv : Γ ⊢[PRAAx] le one L)
    (h : Γ ⊢[PRAAx] budget T G L d y A H L) :
    let R := cost T G L d y
    Γ ⊢[PRAAx] le (L*ap2 (sumF (reference (coordinates T))) (d*(G*d)) y) (limit G d A (R*R*H)) := by
  intro R
  have q := comparison_to_cleared _ _ _ (limit G d A H) _ L
    (cleared _ _ _ _ _ _ _ hG hL hd (funded T G L d y) (all_blocks T G L d y hG hL hd zero) hD)
    (normalize_preserves_value _ _ hv) h
  refine le_congr (.eqRefl _) ?_ q
  unfold limit fourth
  ipra_ring

#print axioms paid
#print axioms unscaled

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadTranslatedMoment
