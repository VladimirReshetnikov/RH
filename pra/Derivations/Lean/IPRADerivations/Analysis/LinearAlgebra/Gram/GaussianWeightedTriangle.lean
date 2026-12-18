import IPRADerivations.Analysis.RationalArithmetic.Norms.GaussianBounds.GaussianFiniteSumSquaredNorm
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianPositiveRealArithmetic

/-! A weighted Cauchy step for Gaussian sums. Two independently
normalized nonnegative factors bound each squared norm. Clearing
their denominators leaves a two-term dot-product inequality, valid
also when one of the weights vanishes. -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalWeightedTriangle

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.PhiLower (le_mul_mono)
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_sq)
open ComplexLogarithmRemainder (normSq)
open GaussianPositiveRealArithmetic (sign numerator natural_representation)
open GaussianRationalHorner (qzero qadd qadd_represents scalar_congr scalar_rescale)
open GaussianRationalMetric (qnormSq qnormSq_represents comparison_to_cleared comparison_of_cleared)
open GaussianRelativeNormTriangle (absDot cauchy triangle_absolute)
open RationalAlgebra (positive_product)
open RationalArgmin (rationalLE denominator_positive)
open RationalArithmetic (represents add multiply)
open RationalConvexSecants (add_natural_representation)
open RationalSupMetric (denominatorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem cross (a b p : PTm n) (h : Γ ⊢[PRAAx] le (p*p) (a*b)) :
    Γ ⊢[PRAAx] le (two*p) (a+b) := by
  apply nat_sqrt_mono
  refine le_trans (le_congr (by ipra_ring) (.eqRefl _) (mul_le_mul_left (two*two) h)) ?_
  let d := zabs (ZT.ofNat a-ZT.ofNat b)
  refine le_of_eq_add (d := d*d) ?_
  apply deriveNat
  simp only [Q.mk_add,map_add]
  unfold d
  rw [zabs_sq]
  simp only [ZT.toZ_sub,ZT.toZ_ofNat]
  ipra_simps
  ring

theorem native (u v A B S T D Q : PTm n)
    (hu : Γ ⊢[PRAAx] le (D*normSq u) (A*S*Q))
    (hv : Γ ⊢[PRAAx] le (D*normSq v) (B*T*Q)) :
    Γ ⊢[PRAAx] le (D*normSq (ComplexLogarithmRemainder.add u v)) ((A+B)*(S+T)*Q) := by
  have dot : Γ ⊢[PRAAx] le ((D*absDot u v)*(D*absDot u v)) ((A*T*Q)*(B*S*Q)) := by
    have first := mul_le_mul_left (D*D) (cauchy (Γ := Γ) u v)
    exact le_trans (le_congr (by ipra_ring) (by ipra_ring) first)
      (le_congr (.eqRefl _) (by ipra_ring) (le_mul_mono hu hv))
  have mixed := cross _ _ _ dot
  exact le_trans (mul_le_mul_left D (triangle_absolute u v))
    (le_congr (by ipra_ring) (by ipra_ring) (add_le_add₂ (add_le_add₂ hu hv) mixed))

private theorem product {a b A B D E : PTm n}
    (ha : Γ ⊢[PRAAx] represents a (ZT.ofNat A) D)
    (hb : Γ ⊢[PRAAx] represents b (ZT.ofNat B) E) :
    Γ ⊢[PRAAx] represents (multiply a b) (ZT.ofNat (A*B)) (D*E) := by
  refine scalar_congr (.eqRefl _) ?_ (.eqRefl _) (RationalRepresentations.represents_multiply _ _ _ _ _ _ ha hb)
  apply ZT.derive
  simp only [ZT.toZ_mul,ZT.toZ_ofNat,Q.mk_mul,map_mul]

private theorem rescale {a : PTm n} (t D : PTm n) (h : Γ ⊢[PRAAx] sign a)
    (e : Γ ⊢[PRAAx] denominatorOf a*t ≐ D) :
    Γ ⊢[PRAAx] represents a (ZT.ofNat (numerator a*t)) D := by
  refine scalar_congr (.eqRefl _) ?_ e (scalar_rescale _ _ _ t (natural_representation a h))
  apply ZT.derive
  simp only [ZT.toZ_mul,ZT.toZ_ofNat,Q.mk_mul,map_mul]

theorem step (u v A B S T : PTm n)
    (hA : Γ ⊢[PRAAx] sign A) (hB : Γ ⊢[PRAAx] sign B)
    (hS : Γ ⊢[PRAAx] sign S) (hT : Γ ⊢[PRAAx] sign T)
    (hu : Γ ⊢[PRAAx] rationalLE (qnormSq u) (multiply A S))
    (hv : Γ ⊢[PRAAx] rationalLE (qnormSq v) (multiply B T)) :
    Γ ⊢[PRAAx] rationalLE (qnormSq (qadd u v)) (multiply (add A B) (add S T)) := by
  let D := denominatorOf A*denominatorOf B
  let F := denominatorOf S*denominatorOf T
  have hd := positive_product (denominator_positive (Γ := Γ) A) (denominator_positive B)
  have hf := positive_product (denominator_positive (Γ := Γ) S) (denominator_positive T)
  have a := rescale (denominatorOf B) D hA (.eqRefl _)
  have b := rescale (denominatorOf A) D hB (mul_comm _ _)
  have s := rescale (denominatorOf T) F hS (.eqRefl _)
  have t := rescale (denominatorOf S) F hT (mul_comm _ _)
  have out := product (add_natural_representation _ _ _ _ D hd a b)
    (add_natural_representation _ _ _ _ F hf s t)
  let E := GaussianRationalThreeTermBudget.denominator u v qzero qzero
  have hE : Γ ⊢[PRAAx] le one E := GaussianRationalThreeTermBudget.denominator_positive u v qzero qzero
  have l := GaussianRationalThreeTermBudget.first_represents (Γ := Γ) u v qzero qzero
  have r := GaussianRationalThreeTermBudget.second_represents (Γ := Γ) u v qzero qzero
  have x := comparison_to_cleared _ _ _ _ _ _ (qnormSq_represents _ _ E hE l) (product a s) hu
  have y := comparison_to_cleared _ _ _ _ _ _ (qnormSq_represents _ _ E hE r) (product b t) hv
  exact comparison_of_cleared _ _ _ _ _ _ (positive_product hE hE) (positive_product hd hf)
    (qnormSq_represents _ _ E hE (qadd_represents _ _ _ _ E hE l r)) out
    (native _ _ _ _ _ _ _ _ x y)

#print axioms step

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalWeightedTriangle

namespace LeanProofs.IPRA.Analysis.GaussianWeightedTriangle

export LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalWeightedTriangle
  (native step)

end LeanProofs.IPRA.Analysis.GaussianWeightedTriangle
