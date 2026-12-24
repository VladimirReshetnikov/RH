import IPRADerivations.AnalyticNumberTheory.HarmonicSums.Elementary.HarmonicFirstDivisor
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.Elementary.HarmonicLabelProduct

/-! # Transporting divisibility through a product

The maps for multiplication and division agree on in-range pairs.
Every image therefore has the current divisor. Preserving divisibility
by each earlier prime gives exactly the required stopping rule. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.HarmonicUpper.Division

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)

structure multiplication (M : PRAModel) (x : M.V) (E K r X t q z : PTm 1)
    (u f p : PTm 2) (A B : PTm 3) : Prop where
  inverse : ∀ l k, lt l E ∈ theory M x → lt k E ∈ theory M x →
    ((inst2 f l (var 0) ≐ k) ∈ theory M x ↔ (inst3 B t k (var 0) ≐ l) ∈ theory M x)
  occupied : ∀ l, lt l E ∈ theory M x → lt (inst2 f l (var 0)) E ∈ theory M x →
    lt l K ∈ theory M x ∧ lt (inst2 f l (var 0)) K ∈ theory M x
  size : ∀ l, lt l E ∈ theory M x → lt (inst2 f l (var 0)) E ∈ theory M x →
    (inst2 u (inst2 f l (var 0)) (var 0) ≐ q * inst2 u l (var 0)) ∈ theory M x
  cut : ∀ l, lt l E ∈ theory M x → lt (inst2 f l (var 0)) E ∉ theory M x →
    le X (q * inst2 u l (var 0)) ∈ theory M x
  earlier : ∀ l i, lt l E ∈ theory M x → lt i t ∈ theory M x →
    lt (inst2 f l (var 0)) E ∈ theory M x →
    (lt (inst3 B i (inst2 f l (var 0)) (var 0)) E ∈ theory M x ↔
      lt (inst3 B i l (var 0)) E ∈ theory M x)
  action : ∀ l j, lt l E ∈ theory M x → lt j r ∈ theory M x →
    lt (inst2 f l (var 0)) E ∈ theory M x →
    (inst3 A (inst2 f l (var 0)) j (var 0) ≐ inst2 p (inst3 A l j (var 0)) z) ∈ theory M x

variable {M : PRAModel} {x : M.V} {E K r X t q z J : PTm 1} {u f p : PTm 2} {A B : PTm 3}

theorem multiplication.label (h : multiplication M x E K r X t q z u f p A B)
    (ht : lt t J ∈ theory M x) :
    labelProduct M x E r X t q z u (stop B E K J) f (quotient B t) p A := by
  refine ⟨?_,h.size,h.cut,?_,?_,h.action⟩
  · intro l k hl hk
    rw [quotient_at]
    exact h.inverse l k hl hk
  · intro l _ removed
    rw [quotient_at]
    exact ((removed_iff B E K l ht).mp removed).2
  · intro l hl hit
    rw [removed_iff B E K _ ht,live_iff B E K l (ipra_fact [ht] => le_of_lt ht)]
    obtain ⟨before,after⟩ := h.occupied l hl hit
    have eq := (h.inverse l _ hl hit).mp (by ipra_derive []; exact .eqRefl _)
    have divides := ipra_fact [hl,eq] => lt_congr eq.eqSymm (.eqRefl _) hl
    constructor
    · rintro ⟨⟨_,none⟩,_⟩
      exact ⟨before,fun i hi found => none i hi ((h.earlier l i hl hi hit).mpr found)⟩
    · rintro ⟨_,none⟩
      exact ⟨⟨after,fun i hi found => none i hi ((h.earlier l i hl hi hit).mp found)⟩,divides⟩

#print axioms multiplication.label

end LeanProofs.IPRA.AnalyticNumberTheory.HarmonicUpper.Division
