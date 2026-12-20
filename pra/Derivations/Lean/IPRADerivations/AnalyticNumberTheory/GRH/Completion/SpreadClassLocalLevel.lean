import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadClassBound
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadClassCharges

/-! Obtain the normalized trace estimate at a single level prime
by counting within that level. No joint character on the two
residue groups is needed for this estimate. -/

set_option autoImplicit false
set_option maxHeartbeats 480000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadClassMass.Lines

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalHorner (qmul)
open GaussianRationalNaturalScale (naturalPoint)
open GaussianRationalMetric (qsub)
open GaussianPositiveRealArithmetic (positive)
open GaussianRationalFiniteSum (sum_canonical)
open GaussianRationalFubini (rowSumBody row_sum_body_at row_sum_at)
open SpreadClassPairing (central coeff character meanEnergy)
open SpreadProjectionPairing (orthogonal)
open SpreadLevelScale (coefficient Level)

variable {n : ℕ} {Γ : List (Fm PTm n)} (a : Lines)

def checks (Y s : PTm 2) (N G x y J z : PTm n) :=
  le two J ⋏ le (ap2 (sumF a.charge) G z) (pred J*pred J*(G*two)) ⋏
  Fm.all (lt (var 0) (Syn.shift G) ⟶
    translates s a.multiply a.divide (Syn.shift N) (var 0) (Syn.shift G) (Syn.shift x) (Syn.shift y) ⋏
    a.check Y s (var 0) (Syn.shift N) (Syn.shift G) (Syn.shift x) (Syn.shift y) (Syn.shift J) (Syn.shift z))

theorem mass (Y s q : PTm 2) (N G x y J z : PTm n)
    (hg : Γ ⊢[PRAAx] le one G)
    (hc : Γ ⊢[PRAAx] central coeff s q N G x y)
    (h : Γ ⊢[PRAAx] a.checks Y s N G x y J z) :
    Γ ⊢[PRAAx] positive (qsub (naturalPoint two) (meanEnergy Y s N G x y)) := by
  unfold checks at h
  ipra_rcases h as ⟨hj,total,rows⟩
  have act : Γ ⊢[PRAAx] action s q a.multiply a.divide N G x y := by
    unfold action
    ipra_enter [hi]
    exact .andI (hc.allOpen.wk.impE hi).andE₁ (rows.allOpen.wk.impE hi).andE₁
  have bound : Γ ⊢[PRAAx] price (ap2 (sumF a.charge) G z) (pred J*pred J) (correlations Y s N G x y) := by
    refine add_prices (rowSumBody (entry Y s)) a.charge G _ z (pairT N (table G x y)) ?_
    ipra_enter [hi] with [hj] using [subst_price,subst_table]
    rw [← row_sum_body_at]
    ipra_rw [row_sum_at _ _ _ _] using [subst_price]
    exact a.row_price _ _ _ _ _ _ _ _ _ hj (rows.allOpen.wk.impE hi).andE₂
  exact mass_bound _ _ _ _ _ _ _ _ _ hg act
    (pay _ _ _ _ (Common.one_le_mul _ _ (pred_pos hj) (pred_pos hj)) (sum_canonical _ _ _) bound total)

theorem level (s : Level n) (b d J z : PTm n) :
    let k := coefficient b
    let x := pairT k s.projection
    let y := pairT d s.input
    (Γ ⊢[PRAAx] le one s.size) → (Γ ⊢[PRAAx] le one s.group) →
    (Γ ⊢[PRAAx] orthogonal s.projection s.size) →
    (Γ ⊢[PRAAx] central coeff s.perm s.inv s.size s.group x y) →
    (Γ ⊢[PRAAx] positive (qsub (naturalPoint two) (qmul (naturalPoint (k*k)) (cell s.projection zero zero)))) →
    (Γ ⊢[PRAAx] a.checks (character s.matrices) s.perm s.size s.group x y J z) →
    (Γ ⊢[PRAAx] s.tests b d) := by
  intro k x y hn hg hp hc hd h
  exact .andI hn (.andI hg (.andI hp (.andI hc (.andI hd (a.mass _ _ _ _ _ _ _ _ _ hg hc h)))))

#print axioms level

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadClassMass.Lines
