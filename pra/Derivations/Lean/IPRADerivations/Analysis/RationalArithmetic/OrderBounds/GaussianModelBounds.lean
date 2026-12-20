import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.GaussianRationalLowerOrder
import IPRADerivations.Foundations.GeneratedModels.Derivations

/-! Gaussian norm comparisons at a point of an arithmetic model.
The denominators may have nonstandard values. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianModelBounds

open_ipra
open LeanProofs.IPRA.Foundations.GeneratedModels (theory of_derivation)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.MaximalContexts (item)
open GaussianCoefficientNameBounds (bounded_radius_mono_den)
open GaussianRationalLowerBounds (lower)
open GaussianRationalLowerOrder (lower_upper_order)
open GaussianRationalMetric (bounded qnormSq squaredTolerance)

variable {M : PRAModel} {x : M.V}

/-- Either comparison with a rational threshold is available in the model. -/
theorem lower_of_not_bounded {q A B : PTm 1} (h : bounded q A B ∉ theory M x) :
    lower q A B ∈ theory M x := by
  have total : (bounded q A B ⋎ lower q A B) ∈ theory M x :=
    of_derivation .nil (RationalArgmin.total (qnormSq q) (squaredTolerance A B))
  exact Or.resolve_left total h

theorem bounded_mono_den {q A B D : PTm 1} (hd : le one D ∈ theory M x)
    (hle : le D B ∈ theory M x) (h : bounded q A B ∈ theory M x) :
    bounded q A D ∈ theory M x :=
  of_derivation (ipra_uses [hd, hle, h]) (bounded_radius_mono_den Prf.hyp0 Prf.hyp1 Prf.hyp2)

/-- For positive S < D, no norm can be at least 1/S and at most 1/D. -/
theorem incompatible {q S D : PTm 1} (hs : le one S ∈ theory M x)
    (h : lt S D ∈ theory M x) (a : lower q one S ∈ theory M x) :
    bounded q one D ∉ theory M x := by
  intro b
  have use := ipra_uses [hs, h, a, b]
  have e := lower_upper_order q one S one D (item use 0)
    (le_trans (Common.one_le_succ _) (item use 1)) (item use 2) (item use 3)
  exact M.sound (le_lt_absurd Fm.bot (le_congr (one_mul _) (one_mul _) e) (item use 1)) ![x] use

#print axioms lower_of_not_bounded
#print axioms bounded_mono_den
#print axioms incompatible

end LeanProofs.IPRA.Analysis.GaussianModelBounds
