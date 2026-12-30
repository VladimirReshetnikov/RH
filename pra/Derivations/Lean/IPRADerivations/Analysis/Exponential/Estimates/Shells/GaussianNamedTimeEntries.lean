import IPRADerivations.Analysis.Exponential.Estimates.Shells.GaussianNamedTimeDecay
import IPRADerivations.Analysis.Exponential.Estimates.Shells.GaussianSignedShellTerms

/-! # Weighted squared exponentials with a named time in each slot

The program uses the time data t and radius parameter U at the slot.
The certificate J bounds the time from below and does not participate
in computing any sample or any sign. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.GaussianNamedTimeShell

open_ipra

open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono_den)
open GaussianEuclideanDistanceName (pointCN)
open GaussianNamedTime (input decayF data decay_bound regular unit_inputs)
open GaussianRationalConjugation (point_bound)
open GaussianRationalMetric (bounded)
open GaussianRationalReciprocal (bound_congr bounded_product_one_left bounded_product_one_right)
open GaussianSignedShell (entry entry_at terms)
open GaussianWeightedSquare (clock)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def sources (f : PR 2) (U t J : PTm 2) (m y : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift m) ⟶ input f (inst2 U (var 0) (Syn.shift y))
    (inst2 t (var 0) (Syn.shift y)) (inst2 J (var 0) (Syn.shift y)))

ipra_subst sources [Syn.subst_shift,Syn.shift_subst]

theorem source_at (f : PR 2) (U t J : PTm 2) (m y j : PTm n)
    (h : Γ ⊢[PRAAx] sources f U t J m y) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] input f (inst2 U j y) (inst2 t j y) (inst2 J j y) := by
  ipra_elim h at j with [hj] using [sources,GaussianNamedTime.subst_input]

theorem weighted_bound (f : PR 2) (U t J w p L : PTm n)
    (h : Γ ⊢[PRAAx] input f U t J) (hw : Γ ⊢[PRAAx] bounded w one one)
    (hl : Γ ⊢[PRAAx] le L J) :
    Γ ⊢[PRAAx] bounded (ap2 (GaussianWeightedSquare.nameF (decayF f)) p
      (GaussianWeightedSquare.data one w (data U t))) one (unit L) := by
  have hd := unit_positive (Γ := Γ) J
  have z := decay_bound f U t J (clock p one) h
  have left := point_bound _ _ _ (le_refl one) (bounded_radius_mono_den (le_refl one) hd z)
  have v := bounded_product_one_right hd (bounded_product_one_left hd left z) hw
  exact bounded_radius_mono_den (unit_positive L)
    (GaussianFactorBudget.power_monotone_length _ _ _ Common.one_le_two hl)
    (bound_congr (GaussianWeightedSquare.sample_at (decayF f) p one w (data U t)).eqSymm
      (by ipra_ring) (.eqRefl _) v)

theorem entry_data (U w t : PTm 2) (j y : PTm n) :
    inst2 (entry one w (data U t)) j y =
      GaussianWeightedSquare.data one (inst2 w j y) (data (inst2 U j y) (inst2 t j y)) := by
  rw [entry_at]
  simp only [inst2,one,PTm.subst_succ,PTm.subst_zero,GaussianNamedTime.subst_data]

theorem entry_regular (f : PR 2) (U t J w : PTm 2) (m y j : PTm n)
    (h : Γ ⊢[PRAAx] sources f U t J m y) (hj : Γ ⊢[PRAAx] lt j m)
    (hw : Γ ⊢[PRAAx] bounded (inst2 w j y) one one) :
    Γ ⊢[PRAAx] pointCN (GaussianWeightedSquare.nameF (decayF f))
      (inst2 (entry one w (data U t)) j y) := by
  rw [entry_data]
  have s := source_at f U t J m y j h hj
  exact GaussianWeightedSquare.regular _ _ _ _ (regular f _ _ _ s) (unit_inputs f _ _ _ s) hw

theorem entry_bound (f : PR 2) (U t J w : PTm 2) (m y j p L : PTm n)
    (h : Γ ⊢[PRAAx] sources f U t J m y) (hj : Γ ⊢[PRAAx] lt j m)
    (hw : Γ ⊢[PRAAx] bounded (inst2 w j y) one one)
    (hl : Γ ⊢[PRAAx] le L (inst2 J j y)) :
    Γ ⊢[PRAAx] bounded (inst2 (terms one w (decayF f) (data U t)) j (pairT p y)) one (unit L) := by
  have e := GaussianNamedFiniteSumFamily.term_at (Γ := Γ) (GaussianWeightedSquare.nameF (decayF f))
    (entry one w (data U t)) j p y
  rw [entry_data] at e
  exact bound_congr e.eqSymm (.eqRefl _) (.eqRefl _)
    (weighted_bound f _ _ _ _ _ _ (source_at f U t J m y j h hj) hw hl)

#print axioms source_at
#print axioms weighted_bound
#print axioms entry_data
#print axioms entry_regular
#print axioms entry_bound

end LeanProofs.IPRA.Analysis.GaussianNamedTimeShell
