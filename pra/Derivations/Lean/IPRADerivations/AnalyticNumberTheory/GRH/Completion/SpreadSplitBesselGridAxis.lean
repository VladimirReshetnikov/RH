import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselAverageTransport

/-! # The two cases for a Bessel coordinate on the grid

A change in the middle coordinate gives zero. Otherwise the scalar
is the unit phase testing equality of the two field coordinates. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel

open_ipra
open LeanProofs.IPRA.Analysis
open RationalArgmin (rationalEq subst_rationalEq)
open RationalGaussianEmbedding (scalarZero subst_scalarZero)
open SpreadClassMass (unitPhase subst_unitPhase unit_hit unit_miss)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q v a b : PTm n}

def gridAxis (q X m l a b : PTm n) :=
  (neg (m ≐ l) ⟶ rationalEq X scalarZero) ⋏
    (m ≐ l ⟶ rationalEq X (fstT (unitPhase q a b)))

ipra_subst gridAxis [subst_rationalEq,subst_scalarZero,subst_unitPhase]

theorem phase_eq (hq : Γ ⊢[PRAAx] le two q) (hz : Γ ⊢[PRAAx] Fm.iff (v ≐ zero) (b ≐ a)) :
    Γ ⊢[PRAAx] unitPhase q zero v ≐ unitPhase q a b := by
  ipra_cases eq_or_ne v zero as [hit,miss] with [hq,hz]
  · exact (unit_hit _ _ _ hq hit).eqTrans (unit_hit _ _ _ hq (hz.andE₁.impE hit)).eqSymm
  · have ne := Prf.impI (miss.wk.impE (hz.andE₂.wk.impE Prf.hyp0))
    exact (unit_miss _ _ _ miss).eqTrans (unit_miss _ _ _ ne).eqSymm

#print axioms phase_eq

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel
