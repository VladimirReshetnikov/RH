import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadAggregateOrbitEntries

/-! The total of the rational correlations clears to the mass of the column Gram matrix for every history. The global bound uses the largest integer allowance permitted for each translate on average. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadAggregateOrbit

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (scalar_congr)
open GaussianRationalMetric (comparison_to_cleared)
open RationalIntegerNormalization (normalize normalize_preserves_value subst_normalize)
open RationalArithmetic (represents)
open RationalArgmin (rationalLE subst_rationalLE)
open SpreadGramEntries (Coordinates channel)
open SpreadGramExchange (mass)
open SpreadGramDiagonal (magnitude)
open SpreadGramCovariance (normBody data subst_data)
open SpreadTranslatedTable (panel subst_panel)
open SpreadTranslatedMoment (payload subst_payload fourth subst_fourth limit subst_limit)
open SpreadTranslatedArray (coordinates cost funded all_blocks subst_cost)
open SpreadGreedyStack (target)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem cleared (X : Coordinates) (T : PTm 3) (G L d x y R : PTm n)
    (hR : Γ ⊢[PRAAx] le one R)
    (p : Γ ⊢[PRAAx] panel X T G L d x y R)
    (hG : Γ ⊢[PRAAx] le one G) (hD : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] represents (total T G L d y)
      (ZT.ofNat (mass X true (G*d) L x)) (fourth R) := by
  have h2 := Common.one_le_mul _ _ hR hR
  have eq : Γ ⊢[PRAAx] ap2 (sumF (normBody X)) ((G*d)*(G*d)) (data G d L x) ≐
      mass X true (G*d) L x :=
    sum_add (magnitude (channel X true false)*magnitude (channel X true false))
      (magnitude (channel X true true)*magnitude (channel X true true))
      ((G*d)*(G*d)) (data G d L x)
  refine scalar_congr (.eqRefl _) (ZT.derive (by rw [ZT.toZ_ofNat,ZT.toZ_ofNat,natEq eq])) (.eqRefl _)
    (SpreadClearedSum.fold (body T) (normBody X) _ (data G d L x) _ _
      (Common.one_le_mul _ _ h2 h2) ?_)
  ipra_enter [ht] with [p,hR,hG,hD] using [subst_panel,subst_data,subst_payload]
  exact entry X T _ _ _ _ _ _ _ hR p hG hD ht

def allowance (T : PTm 3) (G L d y A H : PTm n) :=
  let R := cost T G L d y
  quo (limit G d A (R*R*H)) L

def budget (T : PTm 3) (G L d y A H : PTm n) :=
  rationalLE (total T G L d y)
    (normalize (ZT.ofNat (G*allowance T G L d y A H)) (fourth (cost T G L d y)))

ipra_subst allowance
ipra_subst budget

theorem mass_le (T : PTm 3) (G L d y A H c : PTm n)
    (hG : Γ ⊢[PRAAx] succ (fstT y) ≐ G) (hL : Γ ⊢[PRAAx] target y ≐ L)
    (hd : Γ ⊢[PRAAx] fstT (sndT y) ≐ d) (hD : Γ ⊢[PRAAx] le one d)
    (a : Γ ⊢[PRAAx] budget T G L d y A H) :
    Γ ⊢[PRAAx] le (mass (coordinates T) true (G*d) L (pairT c y))
      (G*allowance T G L d y A H) := by
  have hr := funded (Γ := Γ) T G L d y
  have h2 := Common.one_le_mul _ _ hr hr
  have h4 : Γ ⊢[PRAAx] le one (fourth (cost T G L d y)) := Common.one_le_mul _ _ h2 h2
  have e := cleared _ T G L d _ y _ hr (all_blocks T G L d y hG hL hd c)
    (le_congr (.eqRefl _) hG (Common.one_le_succ _)) hD
  have h := comparison_to_cleared _ _ _ (G*allowance T G L d y A H) _ _
    e (normalize_preserves_value _ _ h4) a
  exact Common.mul_cancel_le h4 (le_congr (.eqRefl _) (mul_comm _ _) h)

#print axioms cleared
#print axioms mass_le

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadAggregateOrbit
