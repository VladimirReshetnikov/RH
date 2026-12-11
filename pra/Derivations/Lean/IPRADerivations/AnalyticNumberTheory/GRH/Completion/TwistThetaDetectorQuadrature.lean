import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaDetectorShellSum
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaDetectorQuadratureBudget

/-! Assemble the actual rational detector fold over the complete left
grid from the per-node bounds of the clipped dyadic shells. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaDetectorQuadrature

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianEuclideanDistanceName (fraction)
open RationalArgmin (rationalLE rationalLE_congr transitive reflexive)
open GaussianRationalSyntheticBounds (add_monotone)
open RationalFiniteSum (sum sum_zero)
open RationalSumSegments (sum_congr split)
open TwistThetaDetectorGrid (harmonicScale gridEnd shellCount panelCount)
open TwistThetaDetectorShellPanels (offset shellPanels offset_zero offset_step offset_final)
open TwistThetaDetectorShellSum (weightedPanelBody rowBounds shell_contribution_le)
open TwistThetaDetectorQuadratureBudget (localCoefficient localBudget accumulatedBudget zero_budget
  add_shell_budget accumulated_bound)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def detectorFold (r : PTm 2) (K T x : PTm n) : PTm n :=
  sum (weightedPanelBody r) (panelCount K T) (pairT K x)

def shellRowBounds (r : PTm 2) (K T k W P C x G : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift G) ⟶
    rowBounds r (Syn.shift K) (Syn.shift T) (Syn.shift k) (var 0) (Syn.shift x)
      (fraction (localCoefficient (Syn.shift C) (Syn.shift W) (Syn.shift P) (var 0))
        (pw two (var 0)*Syn.shift P)))

ipra_subst detectorFold
ipra_subst shellRowBounds [Syn.subst_shift, Syn.shift_subst]

private theorem shell_rows_at (r : PTm 2) (K T k W P C x G g : PTm n)
    (h : Γ ⊢[PRAAx] shellRowBounds r K T k W P C x G) (hg : Γ ⊢[PRAAx] lt g G) :
    Γ ⊢[PRAAx] rowBounds r K T k g x (fraction (localCoefficient C W P g) (pw two g*P)) := by
  ipra_specialize h at g as rows with [hg]
  exact rows

private def prefixBound (r : PTm 2) (K T k W P C x g : PTm n) : Fm PTm n :=
  rationalLE (sum (weightedPanelBody r) (offset K T k g) (pairT K x))
    (accumulatedBudget K k (harmonicScale K T) W P C g)

ipra_subst prefixBound

private theorem prefix_zero (r : PTm 2) (K T k W P C x : PTm n)
    (hT : Γ ⊢[PRAAx] le one T) (hP : Γ ⊢[PRAAx] le one P) :
    Γ ⊢[PRAAx] prefixBound r K T k W P C x zero := by
  let F := harmonicScale K T
  have hF : Γ ⊢[PRAAx] le one F :=
    Common.one_le_of_pos (LeanProofs.IPRA.AnalyticNumberTheory.Primes.fact_pos (gridEnd K T))
  have start := (sum_congr (weightedPanelBody r) (offset_zero K T k hT) (.eqRefl (pairT K x))).eqTrans
    (RationalFiniteSum.sum_zero _ _)
  exact rationalLE_congr start.eqSymm (zero_budget K k F W P C hF hP).eqSymm (reflexive _)

private theorem prefix_succ (r : PTm 2) (K T k W P C x g : PTm n)
    (hK : Γ ⊢[PRAAx] le one K) (hT : Γ ⊢[PRAAx] le one T) (hP : Γ ⊢[PRAAx] le one P)
    (h : Γ ⊢[PRAAx] rowBounds r K T k g x (fraction (localCoefficient C W P g) (pw two g*P)))
    (prev : Γ ⊢[PRAAx] prefixBound r K T k W P C x g) :
    Γ ⊢[PRAAx] prefixBound r K T k W P C x (succ g) := by
  let F := harmonicScale K T
  let A := offset K T k g
  let L := shellPanels K T k g
  let data := pairT K x
  have hF : Γ ⊢[PRAAx] le one F :=
    Common.one_le_of_pos (LeanProofs.IPRA.AnalyticNumberTheory.Primes.fact_pos (gridEnd K T))
  have hD : Γ ⊢[PRAAx] le one (pw two g*P) := by ipra_pos with [hP]
  have hl := shell_contribution_le r K T k g x _ _ hK hT hD h
  have together := add_monotone _ _ _ _ prev hl
  have read := (sum_congr (weightedPanelBody r) (offset_step (Γ := Γ) K T k g) (.eqRefl data)).eqTrans
    (split (weightedPanelBody r) A L data)
  exact rationalLE_congr read.eqSymm (.eqRefl _) (transitive together (add_shell_budget K k F W P C g hK hF hP))

private theorem prefix_bound (r : PTm 2) (K T k W P C x G : PTm n)
    (hK : Γ ⊢[PRAAx] le one K) (hT : Γ ⊢[PRAAx] le one T) (hP : Γ ⊢[PRAAx] le one P)
    (h : Γ ⊢[PRAAx] shellRowBounds r K T k W P C x G) :
    Γ ⊢[PRAAx] prefixBound r K T k W P C x G := by
  ipra_qfind_upto G with (prefixBound r (Syn.shift K) (Syn.shift T) (Syn.shift k)
    (Syn.shift W) (Syn.shift P) (Syn.shift C) (Syn.shift x) (var 0))
  · exact prefix_zero r K T k W P C x hT hP
  · ipra_step [prev, hg] with [hK, hT, hP, h]
    have rows := shell_rows_at r (Syn.shift K) (Syn.shift T) (Syn.shift k) (Syn.shift W)
      (Syn.shift P) (Syn.shift C) (Syn.shift x) (Syn.shift G) (var 0) h hg
    exact prefix_succ r (Syn.shift K) (Syn.shift T) (Syn.shift k) (Syn.shift W) (Syn.shift P)
      (Syn.shift C) (Syn.shift x) (var 0) hK hT hP rows prev

/-- Cover the full detector integral through time 16. The remaining
rational allowance is exactly proportional to the number of shells. -/
theorem detector_fold_le (r : PTm 2) (K k W P C x : PTm n)
    (hK : Γ ⊢[PRAAx] le one K) (hk : Γ ⊢[PRAAx] le one k)
    (hW : Γ ⊢[PRAAx] le one W) (hP : Γ ⊢[PRAAx] le one P)
    (h : Γ ⊢[PRAAx] shellRowBounds r K (pw W k) k W P C x (shellCount W)) :
    Γ ⊢[PRAAx] rationalLE (detectorFold r K (pw W k) x)
      (fraction (C*(two*k*W*P+num 3*shellCount W*k)) P) := by
  let T := pw W k
  let G := shellCount W
  let F := harmonicScale K T
  have hT := pw_one_le hW k
  have hF : Γ ⊢[PRAAx] le one F :=
    Common.one_le_of_pos (LeanProofs.IPRA.AnalyticNumberTheory.Primes.fact_pos (gridEnd K T))
  have exactGrid := sum_congr (weightedPanelBody r) (offset_final K k W hk hT) (.eqRefl (pairT K x))
  exact rationalLE_congr exactGrid (.eqRefl _) (transitive (prefix_bound r K T k W P C x G hK hT hP h)
    (accumulated_bound K k F W P C G hK hF hP))

#print axioms detector_fold_le

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaDetectorQuadrature
