import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborBoxCycle
import IPRADerivations.Analysis.FiniteOperations.FiniteSums.GaussianZeroTestSum
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborModularCount

/-! Estimate the count in one integral box by a literal finite
Fourier sum. All words in this box use the same phase precision
and modulus. There is no asymptotic remainder or limiting step. -/

set_option autoImplicit false
set_option maxHeartbeats 175000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborBox

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianZeroTestSum (average)
open GaussianRationalFiniteSum (sum subst_sum)
open GaussianGammaFactorialValues (natural_congr)
open GaussianRationalNaturalScale (naturalPoint subst_naturalPoint)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalMetric (distanceBounded subst_distanceBounded)
open GaussianCoefficientNameBounds (unit subst_unit)
open SpreadNeighborRankWeights (Program)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def words (A : Program) (radius : PTm 1) (s y : PTm n) :=
  pw (base (inst1 radius (pairT s y))) (inst1 A.base.size y)

def volume (A : Program) (radius : PTm 1) (s y : PTm n) :=
  let M := inst1 A.params.forms y
  let D := modulus A.base.forms A.params.targets M (inst1 A.base.size y)
    (inst1 radius (pairT s y)) (pairT s y)
  pw D M

def panel (A : Program) (radius : PTm 1) (t w s y : PTm n) :=
  kernel A.base.forms A.params.targets (inst1 A.params.forms y) (inst1 A.base.size y)
    (inst1 radius (pairT s y)) t w (pairT s y)

def panelBody (A : Program) (radius : PTm 1) : PTm 2 :=
  let u := sndT (var 1)
  panel A radius (fstT (var 1)) (var 0) (fstT u) (sndT u)

def fourier (A : Program) (radius : PTm 1) (t s y : PTm n) :=
  sum (panelBody A radius) (words A radius s y) (pairT t (pairT s y))

ipra_subst words [subst_base,subst_inst1]
ipra_subst volume [subst_modulus,subst_inst1]
ipra_subst panel [subst_kernel,subst_inst1]
ipra_subst fourier [subst_sum,subst_words]

theorem panel_at (A : Program) (radius : PTm 1) (t w s y : PTm n) :
    Γ ⊢[PRAAx] inst2 (panelBody A radius) w (pairT t (pairT s y)) ≐ panel A radius t w s y := by
  ipra_eval [panelBody,subst_panel]

theorem panel_bound (A : Program) (radius : PTm 1) (t w s y : PTm n) :
    Γ ⊢[PRAAx] distanceBounded (inst2 (panelBody A radius) w (pairT t (pairT s y)))
      (naturalPoint (volume A radius s y * mark (inst2 (congruences A radius) w (pairT s y))))
      one (unit t) := by
  have e := (modular_at (Γ := Γ) A radius s w y).eqSymm
  have a := congrMonus (.eqRefl one) (congrMonus (.eqRefl one) (Common.congrEqb e (.eqRefl zero)))
  exact distance_congr (panel_at _ _ _ _ _ _).eqSymm
    (natural_congr (congrMul (.eqRefl _) a)) (.eqRefl _) (.eqRefl _) (at_word _ _ _ _ _ _ _ _)

theorem fourier_count (A : Program) (radius : PTm 1) (t s y : PTm n) :
    Γ ⊢[PRAAx] distanceBounded (fourier A radius t s y)
      (naturalPoint (volume A radius s y * inst2 (count (congruences A radius) radius A.base.size) s y))
      (words A radius s y) (unit t) := by
  rw [count_at]
  refine average (panelBody A radius) (congruences A radius) (words A radius s y)
    (pairT t (pairT s y)) (pairT s y) (volume A radius s y) t ?_
  ipra_enter [_hw] using [subst_volume,subst_unit,subst_words,subst_naturalPoint,subst_mark,subst_distanceBounded]
  exact panel_bound A radius _ _ _ _

#print axioms fourier_count

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborBox
