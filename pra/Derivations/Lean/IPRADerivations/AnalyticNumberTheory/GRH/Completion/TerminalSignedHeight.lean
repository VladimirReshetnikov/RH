import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Comparison.TerminalCompletionNormHeight
import IPRADerivations.Core.OrderTactics

/-! The long row from a table of signed upper bounds on valuations.
The support extends past the denominator of the powered rational.
The clock leaves an arbitrary extra precision after paying the two
rounding units for the logarithm and the final comparison. -/

set_option autoImplicit false
set_option maxHeartbeats 570000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSignedHeight

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.RationalPrimeProductHeight
  (capDenominator subst_capDenominator denominatorProduct powerCaps signedBounds signed_rational_height)
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open GaussianCoefficientNameBounds (unit)
open GaussianExponentialReference (unit_monotone)
open GaussianPositiveRationalLogarithm (sample)
open GaussianRootSchedule (binaryLength binary_length_correct)
open RationalIntegerNormalization (normalize)
open RationalPrimeValuation (nonzero)
open RationalScalarPowerGaussianEmbedding (power)
open RationalSupMetric (numeratorOf denominatorOf)
open RationalValueBounds (upper)
open TerminalCompletionNormHeight
  (normHeightNumerator normHeightDenominator completionHeightDifference paid_log_nonnegative)
open TerminalLongFormBudget (heightBudget completionCost)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def support (x S extra : PTm n) := succ (denominatorOf (power x S))+extra
def clock (D extra : PTm n) := binaryLength (two*D)+extra

def archimedean (x S U V : PTm n) :=
  le (pw V S*zabs (numeratorOf (power x S))) (pw U S*denominatorOf (power x S))

def reading (T C S m U V D extra : PTm n) (a : ZT n) :=
  upper (fstT (sample (clock D extra) (normHeightNumerator T C S m U)
    (normHeightDenominator T C S m V))) (normalize (ZT.ofNat (m*S)*a) D) one D

private theorem positive (T C : PTm n) :
    Γ ⊢[PRAAx] le one (denominatorProduct T C) := by
  let f : PTm 2 := capDenominator (var 1) (var 0)
  refine prod_one_le_bounded f T C (.allI (.impI ?_))
  simp only [f,inst2,subst_capDenominator,Syn.subst_var,Matrix.cons_val_one,Matrix.cons_val_zero]
  exact Common.one_le_succ _

theorem paid (m S D extra err : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hs : Γ ⊢[PRAAx] le one S)
    (he : Γ ⊢[PRAAx] le two err) :
    let P := unit (clock D extra)
    Γ ⊢[PRAAx] le (two*D) P ⋏ le (D+one*P) (((m*S)*err)*P) := by
  intro P
  have digits : Γ ⊢[PRAAx] le (two*D) P :=
    le_trans (binary_length_correct _).andE₁ (unit_monotone (le_add_right _ _))
  have cost : Γ ⊢[PRAAx] le two ((m*S)*err) :=
    le_congr (one_mul _) (.eqRefl _) (Common.mul_le_mul (Common.one_le_mul _ _ hm hs) he)
  exact .andI digits (by ipra_le! with [digits,mul_le_mul_right P cost])

theorem of_product (T C S m U V D p₀ N b ℓ r v H loss vp vm gp gm idx err : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hs : Γ ⊢[PRAAx] le one S)
    (hv : Γ ⊢[PRAAx] le one V) (hD : Γ ⊢[PRAAx] le one D)
    (he : Γ ⊢[PRAAx] le two err)
    (product : Γ ⊢[PRAAx] le (normHeightDenominator T C S m V) (normHeightNumerator T C S m U))
    (read : Γ ⊢[PRAAx] reading T C S m U V D p₀
      (completionHeightDifference N b ℓ r v H loss vp vm gp gm idx)) :
    Γ ⊢[PRAAx] heightBudget N b ℓ r v H loss vp vm gp gm idx err := by
  have den : Γ ⊢[PRAAx] le one (normHeightDenominator T C S m V) :=
    Common.one_le_mul _ _ (pw_one_le hv S) (positive (powerCaps T C m) C)
  have sign := paid_log_nonnegative (normHeightNumerator T C S m U) (normHeightDenominator T C S m V)
    (clock D p₀) D (m*S) one err _ den product hD (Common.one_le_mul m S hm hs)
    (paid m S D p₀ err hm hs he).andE₂ read
  change Γ ⊢[PRAAx] le (zero+(v*H+two*r*gp+vm+zero))
    (vp+two*idx+completionCost N b ℓ r v+v*(ℓ+loss)+two*r*gm+err+zero) at sign
  unfold heightBudget
  exact le_congr (by ipra_ring) (by ipra_ring) sign

theorem height (x T C₀ S m U V D p₀ N b ℓ r v H loss vp vm gp gm idx err : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hs : Γ ⊢[PRAAx] le one S)
    (hv : Γ ⊢[PRAAx] le one V) (hD : Γ ⊢[PRAAx] le one D)
    (he : Γ ⊢[PRAAx] le two err) (hx : Γ ⊢[PRAAx] nonzero x)
    (places : Γ ⊢[PRAAx] signedBounds T (support x S C₀) x S m)
    (cap : Γ ⊢[PRAAx] archimedean x S U V)
    (read : Γ ⊢[PRAAx] reading T (support x S C₀) S m U V D p₀
      (completionHeightDifference N b ℓ r v H loss vp vm gp gm idx)) :
    Γ ⊢[PRAAx] heightBudget N b ℓ r v H loss vp vm gp gm idx err := by
  let C := support x S C₀
  have product := signed_rational_height x T C S m (pw U S) (pw V S)
    hx (le_add_right _ _) places cap
  exact of_product T C S m U V D p₀ N b ℓ r v H loss vp vm gp gm idx err hm hs hv hD he product read

#print axioms paid
#print axioms height

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSignedHeight
