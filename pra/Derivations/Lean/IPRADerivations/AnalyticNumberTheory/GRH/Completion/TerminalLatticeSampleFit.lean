import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleFrame

/-! At the chosen label the reference entries may themselves
approximate a common frame. Include their discrepancy in the
error and infer a height bound for the frame. -/

set_option autoImplicit false
set_option maxHeartbeats 490000
set_option maxRecDepth 7100

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric distance_radius_mono_den
  distance_triangle_same norm_from_distance_same)
open GaussianRationalMetric (distanceBounded)
open TerminalCrossStack (adjust subst_adjust stack)
open TerminalGeneratorFilling (rect row at_cell subst_rect)
open TerminalGeneratorProjection (approx transport)
open TerminalThetaRows (polynomials width)

variable {n : ℕ} {Γ : List (Fm PTm n)}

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

theorem fit_block (left : Bool) (F P d c b N k G X z T Y E B J R : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (hr : Γ ⊢[PRAAx] le one R)
    (p : Γ ⊢[PRAAx] rect (TerminalThetaRows.observed F P d c b N k G X z) T (b*c) k E B R)
    (s : Γ ⊢[PRAAx] fits left T Y (b*c) k J R) :
    Γ ⊢[PRAAx] rect (stack left (polynomials F P d c b N k G X) (width d) (b*c) k z)
      Y (b*c) k (E+J) (J+B) R := by
  unfold rect row
  ipra_enter [hi,hj] with [hb,hr,p,s] using [subst_rect,subst_fits,TerminalCrossStack.subst_stack]
  exact fit_entry left hr (TerminalThetaRows.at_stack left _ _ _ _ _ _ _ _ _ _ _ _ hb hi hj)
    (at_cell p hi hj) (fit_at left s hi hj)

#print axioms fit_at
#print axioms fit_entry
#print axioms fit_block

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample
