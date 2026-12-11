import IPRADerivations.Analysis.Euler.PositiveAxis.PositiveScaling.GaussianEulerInversePowerProduct
import IPRADerivations.Analysis.Euler.QuadraticSubstitution.GaussianEulerInversePowerSquare
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistSquarePairIndex

/-! The source square-pair weight equals the product of the three
reciprocal factor weights and the positive power of the selected scale,
on the original independent sampling clocks. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistSquarePairReciprocalWeights

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianEulerInversePowerProduct (original_inverse_product)
open GaussianEulerInversePowerSquare (original_inverse_at_square)
open GaussianEulerPositiveScalingConstant
  (nameF data name_regular inverseF inverseData inverse_regular inverse_product subst_inverseData)
open GaussianGammaAdjacentCutoff (multiply_cross)
open GaussianNameArithmetic (multiplyF multiplyData multiply_fast)
open GaussianNameEquivalence (crossEquivalent cross_data_congr cross_refl cross_symm cross_trans)
open GaussianNameRingLaws (multiply_associative multiply_unit_left)
open GaussianEuclideanDistanceName (pointCN)
open TwistSquarePairBox (boxSize boxAddress scaleAt commonAt leftAt rightAt)
open TwistSquarePairIndex (pairSize leftIndex rightIndex backward forward_address occupied_address)

variable {n : ℕ} {Γ : List (Fm PTm n)}

abbrev pairF : PR 2 := multiplyF inverseF inverseF
abbrev tripleF : PR 2 := multiplyF inverseF pairF

def pairData (z B a b : PTm n) : PTm n :=
  multiplyData inverseF inverseF (inverseData z B a one) (inverseData z B b one)

def tripleData (z B a b c : PTm n) : PTm n :=
  multiplyData inverseF pairF (inverseData z B a one) (pairData z B b c)

ipra_subst pairData
ipra_subst tripleData

private theorem inverse_data_congr (z B : PTm n) {a a' d d' : PTm n}
    (ha : Γ ⊢[PRAAx] a ≐ a') (hd : Γ ⊢[PRAAx] d ≐ d') :
    Γ ⊢[PRAAx] inverseData z B a d ≐ inverseData z B a' d' := by
  ipra_congr (inverseData (var 0) (var 1) (var 2) (var 3) : PTm 4)
    with [Prf.eqRefl (Γ := Γ) (Ax := PRAAx) z, Prf.eqRefl (Γ := Γ) (Ax := PRAAx) B, ha, hd]
    using [subst_inverseData]

private theorem inverse_product_integer (z B a b : PTm n)
    (hB : Γ ⊢[PRAAx] le one B) (ha : Γ ⊢[PRAAx] le one a) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] crossEquivalent inverseF pairF (inverseData z B (a*b) one) (pairData z B a b) := by
  have law := original_inverse_product z B a one b one
    (.andI hB (.andI (.andI ha (le_refl one)) (.andI hb (le_refl one))))
  exact cross_data_congr _ _ _ _ _ _ (inverse_data_congr z B (.eqRefl _) (one_mul one)) (.eqRefl _) law

private theorem inverse_square_integer (z B a : PTm n)
    (hB : Γ ⊢[PRAAx] le one B) (ha : Γ ⊢[PRAAx] le one a) :
    Γ ⊢[PRAAx] crossEquivalent inverseF inverseF (inverseData z B (a*a) one)
      (inverseData (ComplexLogarithmRemainder.add z z) B a one) := by
  have law := original_inverse_at_square z B a one (.andI hB (.andI ha (le_refl one)))
  exact cross_data_congr _ _ _ _ _ _ (inverse_data_congr z B (.eqRefl _) (one_mul one)) (.eqRefl _) law

private theorem inverse_integer_regular (z B a : PTm n)
    (hB : Γ ⊢[PRAAx] le one B) (ha : Γ ⊢[PRAAx] le one a) :
    Γ ⊢[PRAAx] pointCN inverseF (inverseData z B a one) :=
  inverse_regular z B a one (.andI hB (.andI ha (le_refl one)))

private theorem pair_regular (z B a b : PTm n)
    (hB : Γ ⊢[PRAAx] le one B) (ha : Γ ⊢[PRAAx] le one a) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] pointCN pairF (pairData z B a b) :=
  multiply_fast _ _ _ _ (inverse_integer_regular z B a hB ha) (inverse_integer_regular z B b hB hb)

private theorem triple_regular (z B a b c : PTm n)
    (hB : Γ ⊢[PRAAx] le one B) (ha : Γ ⊢[PRAAx] le one a)
    (hb : Γ ⊢[PRAAx] le one b) (hc : Γ ⊢[PRAAx] le one c) :
    Γ ⊢[PRAAx] pointCN tripleF (tripleData z B a b c) :=
  multiply_fast _ _ _ _ (inverse_integer_regular z B a hB ha) (pair_regular z B b c hB hb hc)

private theorem inverse_triple_integer (z B a b c : PTm n)
    (hB : Γ ⊢[PRAAx] le one B) (ha : Γ ⊢[PRAAx] le one a)
    (hb : Γ ⊢[PRAAx] le one b) (hc : Γ ⊢[PRAAx] le one c) :
    Γ ⊢[PRAAx] crossEquivalent inverseF tripleF (inverseData z B (a*(b*c)) one)
      (tripleData z B a b c) := by
  have hbc := Common.one_le_mul b c hb hc
  have left := inverse_integer_regular z B a hB ha
  have product := inverse_product_integer z B a (b*c) hB ha hbc
  have expand := multiply_cross _ _ _ _ _ _ _ _ left left
    (inverse_integer_regular z B (b*c) hB hbc) (pair_regular z B b c hB hb hc)
    (cross_refl _ _ left) (inverse_product_integer z B b c hB hb hc)
  exact cross_trans _ _ _ _ _ _ product expand

/-- At any exact factorization `s*a*b = (g*u*v)^2` the original
pair weight factors with the actual positive scaling power at `s`. -/
theorem pair_weight_factors (z B s a b g u v : PTm n)
    (hB : Γ ⊢[PRAAx] le one B)
    (hs : Γ ⊢[PRAAx] le one s) (ha : Γ ⊢[PRAAx] le one a) (hb : Γ ⊢[PRAAx] le one b)
    (hg : Γ ⊢[PRAAx] le one g) (hu : Γ ⊢[PRAAx] le one u) (hv : Γ ⊢[PRAAx] le one v)
    (argument : Γ ⊢[PRAAx] s*(a*b) ≐ (g*u*v)*(g*u*v)) :
    Γ ⊢[PRAAx] crossEquivalent pairF (multiplyF nameF tripleF) (pairData z B a b)
      (multiplyData nameF tripleF (data z B s one) (tripleData (ComplexLogarithmRemainder.add z z) B g u v)) := by
  let zz := ComplexLogarithmRemainder.add z z
  let m := g*(u*v)
  let w := pairData z B a b
  let c := data z B s one
  let inv := inverseData z B s one
  have hm := Common.one_le_mul g (u*v) hg (Common.one_le_mul u v hu hv)
  have sameArgument : Γ ⊢[PRAAx] s*(a*b) ≐ m*m :=
    argument.eqTrans (congrMul (mul_assoc g u v) (mul_assoc g u v))
  have square := inverse_square_integer z B m hB hm
  have squareOnPair : Γ ⊢[PRAAx] crossEquivalent inverseF inverseF
      (inverseData z B (s*(a*b)) one) (inverseData zz B m one) :=
    cross_data_congr _ _ _ _ _ _
      (inverse_data_congr z B sameArgument.eqSymm (.eqRefl one)) (.eqRefl _) square
  have expand := inverse_triple_integer zz B g u v hB hg hu hv
  have combine := inverse_triple_integer z B s a b hB hs ha hb
  have scaled := cross_trans _ _ _ _ _ _ (cross_symm _ _ _ _ combine)
    (cross_trans _ _ _ _ _ _ squareOnPair expand)
  have source := Prf.andI hB (Prf.andI hs (le_refl (Γ := Γ) one))
  have hc := name_regular z B s one source
  have hi := inverse_regular z B s one source
  have hw := pair_regular z B a b hB ha hb
  have multiply := multiply_cross _ _ _ _ _ _ _ _ hc hc
    (triple_regular z B s a b hB hs ha hb) (triple_regular zz B g u v hB hg hu hv)
    (cross_refl _ _ hc) scaled
  have regroup := multiply_associative nameF inverseF pairF c inv w hc hi hw
  have cancel := multiply_unit_left (multiplyF nameF inverseF) pairF
    (multiplyData nameF inverseF c inv) w _ (multiply_fast _ _ _ _ hc hi) hw
    (inverse_product z B s one source)
  exact cross_trans _ _ _ _ _ _ (cross_symm _ _ _ _ cancel)
    (cross_trans _ _ _ _ _ _ regroup multiply)

private def weightLaw (N i j : PTm n) : Fm PTm n :=
  let R := two*N
  let a := leftIndex N i
  let b := rightIndex N i
  let w := commonAt R j*leftAt R j*rightAt R j
  scaleAt R j*(a*b) ≐ w*w

ipra_subst weightLaw
  [TwistSquarePairBox.subst_scaleAt, TwistSquarePairBox.subst_commonAt, TwistSquarePairBox.subst_leftAt,
    TwistSquarePairBox.subst_rightAt, TwistSquarePairIndex.subst_leftIndex, TwistSquarePairIndex.subst_rightIndex]

/-- On an occupied box address, the two original reciprocal factors are
the scale power times the three doubled-exponent reciprocal factors. -/
theorem occupied_box_weight (z B N j : PTm n) (hB : Γ ⊢[PRAAx] le one B) (hN : Γ ⊢[PRAAx] le one N)
    (hj : Γ ⊢[PRAAx] lt j (boxSize N))
    (inside : Γ ⊢[PRAAx] lt (backward N j) (pairSize N)) :
    let i := backward N j
    let R := two*N
    Γ ⊢[PRAAx] crossEquivalent pairF (multiplyF nameF tripleF)
      (pairData z B (leftIndex N i) (rightIndex N i))
      (multiplyData nameF tripleF (data z B (scaleAt R j) one)
        (tripleData (ComplexLogarithmRemainder.add z z) B (commonAt R j) (leftAt R j) (rightAt R j))) := by
  intro i R
  ipra_obtain ⟨kept, reached⟩ := occupied_address N j hN hj inside
  have found : Γ ⊢[PRAAx] weightLaw N i (boxAddress N (leftIndex N i) (rightIndex N i)) :=
    (forward_address N i hN inside kept).andE₂.andE₂.andE₂
  have law : Γ ⊢[PRAAx] weightLaw N i j := by
    ipra_eqSubst (weightLaw (Syn.shift N) (Syn.shift i) (var 0)) using reached, found
      [subst_weightLaw, i]
  exact pair_weight_factors z B (scaleAt R j) (leftIndex N i) (rightIndex N i)
    (commonAt R j) (leftAt R j) (rightAt R j) hB (Common.one_le_succ _) (Common.one_le_succ _)
    (Common.one_le_succ _) (Common.one_le_succ _) (Common.one_le_succ _) (Common.one_le_succ _) law

#print axioms occupied_box_weight

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistSquarePairReciprocalWeights
