import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quartic.ComplexQuarticShellTail
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.WeightedSums.GaussianAbelBounds

/-! # Geometric phase bands for Abel summation -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.GaussianAbelVariation

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (positive_product)
open GaussianRationalMetric (bounded)
open GaussianRationalReciprocal (bound_congr)

export GaussianAbelBounds (prefixRadius subst_prefixRadius weightDifference weight_at prefix_at
  monotone_variation_bound bounded_terminal_scaled_bound zero_boundary_scaled_bound zero_boundary_bound
  positive_variation_bound zero_boundary_positive_bound)

variable {n : ℕ} {Γ : List (Fm PTm n)}

open GaussianCoefficientNameBounds (unit unit_positive subst_unit)

/-- Cleared root-drop coefficient on a geometric phase band. -/
def bandScale (p B t : PTm n) : PTm n := num 3*(unit t*B*unit p)
/-- Phase variation allowance per step on a geometric phase band. -/
def bandAllowance (K p R B : PTm n) : PTm n := unit K*(num 3*R*unit p+two*B)
/-- Common positive denominator for a geometric phase band. -/
def bandDen (K p B t : PTm n) : PTm n := unit K*(unit t*B*unit p)

ipra_subst bandScale [subst_unit]
ipra_subst bandAllowance [subst_unit]
ipra_subst bandDen [subst_unit]

theorem bandDen_positive (K p B t : PTm n) (hB : Γ ⊢[PRAAx] le one B) :
    Γ ⊢[PRAAx] le one (bandDen K p B t) :=
  positive_product _ _ (unit_positive K)
    (positive_product _ _ (positive_product _ _ (unit_positive t) hB) (unit_positive p))

/-- Any weighted-phase body evaluated at consecutive indices starting at
`start` satisfies the geometric band monotone drop-row bound. -/
theorem weighted_phase_drop_row (g : PTm 2) (x start i K p a b tpos tneg den R d t B : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (hab : Γ ⊢[PRAAx] le b (d*a)) (hd : Γ ⊢[PRAAx] le one den)
    (hR : Γ ⊢[PRAAx] bounded (ComplexPhase.coefficient tpos tneg den) R one)
    (hRs : Γ ⊢[PRAAx] le R start) (ht : Γ ⊢[PRAAx] le (unit (d*t)) start)
    (hB : Γ ⊢[PRAAx] le one B) (hBs : Γ ⊢[PRAAx] le B start)
    (hw : Γ ⊢[PRAAx] inst2 g i x ≐
      ComplexQuarticVariation.weightedPhase K p a b tpos tneg den (succ (start+i)))
    (hw' : Γ ⊢[PRAAx] inst2 g (succ i) x ≐
      ComplexQuarticVariation.weightedPhase K p a b tpos tneg den (succ (start+succ i))) :
    let y := ComplexQuarticShellTail.rootData start K a b
    let v := offB rwG
    Γ ⊢[PRAAx] le (inst2 v (succ i) y) (inst2 v i y) ⋏ (le (inst2 v i y) (inst2 v zero y) ⋏
      bounded (inst2 (weightDifference g) i x)
        (bandScale p B t*monus (inst2 v i y) (inst2 v (succ i) y)+bandAllowance K p R B)
        (bandDen K p B t)) := by
  dsimp only
  let N := succ (start+i)
  have first : Γ ⊢[PRAAx] le (succ start) N := Order.succ_le_succ (le_add_right start i)
  have hN := le_trans (le_succ_self _) first
  have e := ComplexQuarticShellTail.root_at (Γ := Γ) start i K a b
  have e' := ComplexQuarticShellTail.next_root_at (Γ := Γ) start i K a b
  have e0 := ComplexQuarticShellTail.root_at_zero (Γ := Γ) start K a b
  refine .andI (le_congr e'.eqSymm e.eqSymm (rw_anti K a b (le_succ_self N)))
    (.andI (le_congr e.eqSymm e0.eqSymm (rw_anti K a b first)) ?_)
  have w' : Γ ⊢[PRAAx] inst2 g (succ i) x ≐
      ComplexQuarticVariation.weightedPhase K p a b tpos tneg den (succ N) :=
    hw'.eqTrans (by
      ipra_congr (ComplexQuarticVariation.weightedPhase (var 0) (var 1) (var 2) (var 3)
        (var 4) (var 5) (var 6) (var 7) : PTm 8)
        with [.eqRefl _,.eqRefl _,.eqRefl _,.eqRefl _,.eqRefl _,.eqRefl _,.eqRefl _,congrSucc (add_succ start i)])
  rw [weight_at]
  refine bound_congr (GaussianRationalSyntheticDivision.qsub_congr hw.eqSymm w'.eqSymm) ?_ (.eqRefl _)
    (GaussianRationalDistanceOrder.distance_symmetric _ _ _ _ (bandDen_positive K p B t hB)
      (ComplexQuarticVariation.weighted_phase_geometric_shell_unit_at K p a b tpos tneg den N R d t B
        (.andI (Common.one_le_succ _) hd) hR (le_trans hRs hN) hb hab (le_trans ht hN) hB (le_trans hBs hN)))
  refine (show Γ ⊢[PRAAx] num 3*monus (rootWeight K a b N) (rootWeight K a b (succ N))*
      (unit t*B*unit p)+bandAllowance K p R B ≐
      bandScale p B t*monus (rootWeight K a b N) (rootWeight K a b (succ N))+bandAllowance K p R B by
    unfold bandScale; ipra_ring).eqTrans ?_
  exact congrAdd (congrMul (.eqRefl _) (congrMonus e.eqSymm e'.eqSymm)) (.eqRefl _)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.GaussianAbelVariation
