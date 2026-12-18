import IPRADerivations.Analysis.LinearAlgebra.Gram.GaussianGramSampleFloor
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleCompareGrid

/-! # Recover the Gram floor at every later grid

Check rank and resolution on a preliminary grid v. The inverse
of its Gram matrix fixes the required accuracy. Every grid u ≥ v
then gives the same lower bound, even if its entries differ. -/

set_option autoImplicit false
set_option maxHeartbeats 820000
set_option maxRecDepth 13000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianGramEstimates (sampleDemand sampleDenominator sampled_floor)
open GaussianRationalDistanceOrder (distance_symmetric distance_triangle_same)
open GaussianPolynomialDeterminantTerms (subst_cell)
open TerminalGeneratorFilling (filling rect at_cell subst_rect)
open TerminalReferenceGram (reference_shape)
open TerminalRowGramVariation (entriesClose rowClose)
open TerminalTraceGram (Data)

private theorem close_of_readings {n : ℕ} {Γ : List (Fm PTm n)} {P X Y b m E B R : PTm n}
    (hr : Γ ⊢[PRAAx] le one R)
    (x : Γ ⊢[PRAAx] rect P X b m E B R) (y : Γ ⊢[PRAAx] rect P Y b m E B R) :
    Γ ⊢[PRAAx] entriesClose X Y b m (E+E) R := by
  unfold entriesClose rowClose
  ipra_enter [hi,hj] with [hr,x,y] using [subst_rect,subst_cell]
  exact distance_triangle_same _ _ _ _ _ _ hr
    (distance_symmetric _ _ _ _ hr (at_cell x hi hj).andE₁) (at_cell y hi hj).andE₁

variable {Γ : List (Fm PTm 1)}
variable (a : Data 1) (L r K u v i : PTm 1)

def earlierDenominator :=
  sampleDenominator (referenceAt a L r v i) (a.rows*a.classes) a.columns

def earlierDemand :=
  let E := errorAt a L K zero
  sampleDemand (referenceAt a L r v i) (a.rows*a.classes) a.columns (E+E) (capAt a L K zero)

def earlierRank :=
  independentAt a L r v i ⋏ le (sharedGrid a L (earlierDemand a L r K v i)) v

theorem gram_floor_of_earlier (ha : Γ ⊢[PRAAx] admissible a) (hb : Γ ⊢[PRAAx] le one a.rows)
    (hx : Γ ⊢[PRAAx] le one a.support) (hr : Γ ⊢[PRAAx] le r a.columns)
    (hf : Γ ⊢[PRAAx] filling a.filling a.rows a.coordinates K)
    (hi : Γ ⊢[PRAAx] lt i a.degree) (hu : Γ ⊢[PRAAx] le v u)
    (h : Γ ⊢[PRAAx] earlierRank a L r K v i) :
    Γ ⊢[PRAAx] gramFloor a L r u i (earlierDenominator a L r v i) := by
  let R := earlierDemand a L r K v i
  have hR : Γ ⊢[PRAAx] le one R := Common.one_le_succ _
  have hv : Γ ⊢[PRAAx] le R v := le_trans (le_add_left _ _) h.andE₂
  have x := shared_reading a L r K u v i R ha hb hx hr hf hi hR (le_trans h.andE₂ hu) hv
  have y := shared_reading a L r K v v i R ha hb hx hr hf hi hR h.andE₂ hv
  exact sampled_floor (Y := referenceAt a L r v i) (A := referenceAt a L r u i)
    (reference_shape _ _ _ _ _ _ _ _ _ _ _) h.andE₁ (le_refl R)
    (radius_of_rect _ _ _ _ _ _ _ x) (radius_of_rect _ _ _ _ _ _ _ y)
    (close_of_readings hR x y)

#print axioms gram_floor_of_earlier

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample
