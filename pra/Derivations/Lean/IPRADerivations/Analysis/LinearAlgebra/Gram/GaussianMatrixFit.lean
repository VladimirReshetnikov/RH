import IPRADerivations.Analysis.Polynomials.Determinants.GaussianPolynomialDeterminantTerms
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianRationalConjugation
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.GaussianApproximation
import IPRADerivations.Core.LogicTactics
import IPRADerivations.Core.SpecializeTactic

/-! # Entrywise error for rectangular Gaussian rational matrices

Compare a matrix, optionally conjugated, to another with absolute
tolerance J/R. The reference can itself be an approximation. Keep
the original declaration names for users of the sampling lemmas. -/

set_option autoImplicit false
set_option maxHeartbeats 490000
set_option maxRecDepth 7100

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalConjugation (point point_bound point_distance subst_point)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric distance_radius_mono_den
  distance_radius_mono_same distance_triangle_same norm_from_distance_same)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalPowerDifference (distance_refl_zero)
open TerminalGeneratorProjection (approx)

variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace TerminalCrossStack

def adjust (left : Bool) (q : PTm n) := if left then point q else q

theorem subst_adjust (left : Bool) {m : ℕ} (σ : Fin n → PTm m) (q : PTm n) :
    Syn.subst σ (adjust left q) = adjust left (Syn.subst σ q) := by
  cases left
  · rfl
  · exact subst_point _ _

end TerminalCrossStack

theorem TerminalGeneratorGram.conjugate {x y E B R : PTm n} (hR : Γ ⊢[PRAAx] le one R)
    (h : Γ ⊢[PRAAx] approx x y E B R) :
    Γ ⊢[PRAAx] approx (point x) (point y) E B R :=
  .andI (point_distance _ _ _ _ hR h.andE₁) (point_bound _ _ _ (le_refl one) h.andE₂)

namespace TerminalLatticeSample

open TerminalCrossStack (adjust subst_adjust)

def fitRow (left : Bool) (T Y k J R i : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift k) ⟶
    distanceBounded (adjust left (cell (Syn.shift T) (Syn.shift i) (var 0)))
      (cell (Syn.shift Y) (Syn.shift i) (var 0)) (Syn.shift J) (Syn.shift R))

def fits (left : Bool) (T Y h k J R : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift h) ⟶ fitRow left (Syn.shift T) (Syn.shift Y) (Syn.shift k)
    (Syn.shift J) (Syn.shift R) (var 0))

ipra_subst fitRow [Syn.subst_shift,Syn.shift_subst,subst_adjust]
ipra_subst fits [Syn.subst_shift,Syn.shift_subst]

theorem fit_at (left : Bool) {T Y h k J R i j : PTm n} (f : Γ ⊢[PRAAx] fits left T Y h k J R)
    (hi : Γ ⊢[PRAAx] lt i h) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] distanceBounded (adjust left (cell T i j)) (cell Y i j) J R := by
  ipra_specialize f at i as r with [hi] using [fits]
  ipra_elim r at j with [hj] using [fitRow,subst_adjust]

theorem fit_entry (left : Bool) {x u t y E B J R : PTm n}
    (hr : Γ ⊢[PRAAx] le one R) (e : Γ ⊢[PRAAx] x ≐ adjust left u)
    (a : Γ ⊢[PRAAx] approx u t E B R)
    (d : Γ ⊢[PRAAx] distanceBounded (adjust left t) y J R) :
    Γ ⊢[PRAAx] approx x y (E+J) (J+B) R := by
  have b : Γ ⊢[PRAAx] approx (adjust left u) (adjust left t) E B R := by
    cases left
    · exact a
    · exact TerminalGeneratorGram.conjugate hr a
  exact .andI (distance_triangle_same _ _ _ _ _ _ hr
    (distance_congr e.eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _) b.andE₁) d)
    (norm_from_distance_same (le_refl one)
      (distance_radius_mono_den (le_refl one) hr (distance_symmetric _ _ _ _ hr d)) b.andE₂)

theorem fit_self (T b k J R : PTm n) (hr : Γ ⊢[PRAAx] le one R) :
    Γ ⊢[PRAAx] fits false T T b k J R := by
  unfold fits fitRow
  ipra_enter [hi,hj] with [hr] using [subst_adjust,subst_cell]
  exact distance_radius_mono_same hr (zero_le _) (distance_refl_zero _ _ hr)

theorem fit_weaken (left : Bool) {T Y b k J R S : PTm n}
    (hr : Γ ⊢[PRAAx] le one R) (h : Γ ⊢[PRAAx] le R S)
    (f : Γ ⊢[PRAAx] fits left T Y b k J S) :
    Γ ⊢[PRAAx] fits left T Y b k J R := by
  unfold fits fitRow
  ipra_enter [hi,hj] with [hr,h,f] using [subst_adjust,subst_cell,subst_fits]
  exact distance_radius_mono_den hr h (fit_at left f hi hj)

#print axioms fit_at
#print axioms fit_entry
#print axioms fit_self
#print axioms fit_weaken

end TerminalLatticeSample
end LeanProofs.IPRA.AnalyticNumberTheory.GRH
