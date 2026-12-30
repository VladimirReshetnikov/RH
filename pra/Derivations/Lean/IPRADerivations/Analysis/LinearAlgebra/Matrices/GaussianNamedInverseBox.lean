import IPRADerivations.Analysis.Exponential.Estimates.Shells.GaussianEnergyEntry
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianNamedLeftInverse

/-! # Pulling a small box back through a named matrix

A single sum of inverse row radii suffices for every input coordinate.
The estimate also accepts any larger bound, so a family of matrices
can share one denominator. The change of scale composes from one
matrix action to the next without forming matrix products. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.GaussianNamedInverseBox

open_ipra

open GaussianCoefficientNameBounds (bounded_radius_mono)
open GaussianNameEquivalence (crossEquivalent)
open GaussianNamedEnergy (inside subst_inside)
open GaussianNamedFiniteProductFamily (regularRows radius subst_radius subst_regularRows)
open GaussianNamedLeftInverse (inverse subst_inverse)
open GaussianNamedLinearForm (nameF data)
open GaussianNamedMatrixAction (matrix row address inputs subst_matrix subst_inputs)
open GaussianRationalMetric (bounded subst_bounded)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def next (B H : PTm n) := two*B*(H+one)

private def rowCost (h : PR 2) (v : PTm 2) : PTm 2 :=
  radius h v (fstT (var 1)) (pairT (var 0) (sndT (var 1)))

def budget (h : PR 2) (v : PTm 2) (K N z : PTm n) :=
  ap2 (sumF (rowCost h v)) N (pairT K z)

ipra_subst next
ipra_subst budget

theorem le_next (B H : PTm n) : Γ ⊢[PRAAx] le B (next B H) := by
  have step : Γ ⊢[PRAAx] le B (two*B) :=
    le_congr (one_mul B) (.eqRefl _) (mul_le_mul_right B Common.one_le_two)
  exact le_trans step (le_congr (Common.mul_one_right _) (.eqRefl _)
    (mul_le_mul_left (two*B) (le_add_left one H)))

theorem next_positive (B H : PTm n) (hb : Γ ⊢[PRAAx] le one B) :
    Γ ⊢[PRAAx] le one (next B H) :=
  le_trans hb (le_next B H)

theorem radius_le_budget (h : PR 2) (v : PTm 2) (K N z i : PTm n)
    (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] le (radius h v K (pairT i z)) (budget h v K N z) := by
  have read : Γ ⊢[PRAAx] inst2 (rowCost h v) i (pairT K z) ≐ radius h v K (pairT i z) := by
    ipra_eval [rowCost,subst_radius]
  exact le_congr read (.eqRefl _) (term_le_sum (rowCost h v) (x := pairT K z) hi)

/-- A recovered coordinate obeys the input box bound at any precision. -/
theorem coordinate (f g h : PR 2) (u v : PTm 2) (K x y z r B H p : PTm n)
    (hg : Γ ⊢[PRAAx] regularRows g u K y) (hh : Γ ⊢[PRAAx] regularRows h v K z)
    (eq : Γ ⊢[PRAAx] crossEquivalent f (nameF g h u v) x (data K y z))
    (cap : Γ ⊢[PRAAx] le (radius h v K z) H)
    (hb : Γ ⊢[PRAAx] le one B) (hr : Γ ⊢[PRAAx] le (two*(two*next B H)) r)
    (box : Γ ⊢[PRAAx] inside g u K y zero r (two*next B H)) :
    Γ ⊢[PRAAx] bounded (ap2 f p x) r (two*B) := by
  have pos := next_positive B H hb
  have est := GaussianNamedLinearForm.bound g h f u v K y z x H r (next B H) p pos hr hg hh cap box eq
  refine bounded_radius_mono _ _ _ _ _ pos (Common.one_le_two_mul _ hb) ?_ est
  unfold next
  exact le_congr (.eqRefl _) (by ipra_ring) (le_refl (((H+one)*r)*(two*B)))

theorem backwards (f g h : PR 2) (t u v : PTm 2) (N K x y z r B H p : PTm n)
    (hf : Γ ⊢[PRAAx] regularRows f t N x) (hg : Γ ⊢[PRAAx] matrix g u K N y)
    (hh : Γ ⊢[PRAAx] matrix h v N K z) (inv : Γ ⊢[PRAAx] inverse g h u v K N y z)
    (cap : Γ ⊢[PRAAx] le (budget h v K N z) H)
    (hb : Γ ⊢[PRAAx] le one B) (hr : Γ ⊢[PRAAx] le (two*(two*next B H)) r)
    (box : Γ ⊢[PRAAx] inside (nameF f g t u) address K (inputs N x y) zero r (two*next B H)) :
    Γ ⊢[PRAAx] inside f t N x p r (two*B) := by
  have reg := GaussianNamedMatrixAction.regular f g t u N K x y hf hg
  unfold inside
  ipra_enter [hi] with [hf,hg,hh,inv,reg,cap,hb,hr,box] using [subst_matrix,subst_inverse,subst_inputs,
    subst_inside,subst_budget,subst_next,subst_regularRows,subst_bounded]
  ipra_scope i sh Δ shifting [N,K,x,y,z,r,B,H,p]
  have weights := row h v N' K' z' i hh hi
  have eq := GaussianNamedLeftInverse.roundtrip f g h t u v N' K' x' y' z' i hf hg hh inv hi
  exact coordinate f (nameF f g t u) h address v K' (inst2 t i x') (inputs N' x' y')
    (pairT i z') r' B' H' p' reg weights eq
    (le_trans (radius_le_budget h v K' N' z' i hi) cap) hb hr box

theorem backwards_auto (f g h : PR 2) (t u v : PTm 2) (N K x y z r B : PTm n)
    (hf : Γ ⊢[PRAAx] regularRows f t N x) (hg : Γ ⊢[PRAAx] matrix g u K N y)
    (hh : Γ ⊢[PRAAx] matrix h v N K z) (inv : Γ ⊢[PRAAx] inverse g h u v K N y z)
    (hb : Γ ⊢[PRAAx] le one B)
    (hr : Γ ⊢[PRAAx] le (two*(two*next B (budget h v K N z))) r)
    (box : Γ ⊢[PRAAx] inside (nameF f g t u) address K (inputs N x y) zero r
      (two*next B (budget h v K N z))) :
    Γ ⊢[PRAAx] inside f t N x zero r (two*B) :=
  backwards f g h t u v N K x y z r B _ zero hf hg hh inv (le_refl _) hb hr box

/-- Carry an escape certificate through a change of coordinates. The
input witness may use any precision. Precision zero suffices at the output. -/
theorem transport (f g h : PR 2) (t u v : PTm 2) (N K x y z r B H base : PTm n)
    (hg : Γ ⊢[PRAAx] matrix g u K N y) (hh : Γ ⊢[PRAAx] matrix h v N K z)
    (inv : Γ ⊢[PRAAx] inverse g h u v K N y z)
    (cap : Γ ⊢[PRAAx] le (budget h v K N z) H)
    (hb : Γ ⊢[PRAAx] le one B) (cut : Γ ⊢[PRAAx] le (two*(two*next B H)) (fstT base))
    (src : Γ ⊢[PRAAx] GaussianEnergyShell.vector f t N x r base (two*B)) :
    Γ ⊢[PRAAx] GaussianEnergyShell.vector (nameF f g t u) address K (inputs N x y)
      r base (two*next B H) := by
  have hf := src.andE₁
  refine .andI (GaussianNamedMatrixAction.regular _ _ _ _ _ _ _ _ hf hg) (.impI ?_)
  ipra_branch late with [hf,hg,hh,inv,cap,hb]
  have hr := le_trans cut.wk late
  have hx := src.andE₂.wk.impE late
  refine GaussianEnergyShell.escapes_at _ _ _ _ _ _ zero (.impI ?_)
  ipra_branch box with [hf,hg,hh,inv,cap,hb,hr,hx]
  unfold GaussianEnergyShell.escapes at hx
  ipra_rcases hx as out with [hf,hg,hh,inv,cap,hb,hr,box] using [subst_matrix,subst_inverse,
    subst_inputs,subst_inside,subst_budget,subst_next,subst_regularRows]
  exact out.impE (backwards f g h t u v _ _ _ _ _ _ _ _ (var 0) hf hg hh inv cap hb hr box)

#print axioms transport
#print axioms le_next
#print axioms next_positive
#print axioms radius_le_budget
#print axioms coordinate
#print axioms backwards
#print axioms backwards_auto

end LeanProofs.IPRA.Analysis.GaussianNamedInverseBox
