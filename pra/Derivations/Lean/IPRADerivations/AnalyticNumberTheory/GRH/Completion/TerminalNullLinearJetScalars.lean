import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullVariableComparison

/-! Separate factorial weights in the product of divided powers. -/

set_option autoImplicit false
set_option maxHeartbeats 840000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalSyntheticBounds (natCode natCode_multiply natCode_congr)
open RationalGaussianEmbedding (embed subst_embed embed_multiply)
open RationalGaussianRealPart (embed_congr)
open RationalArithmetic (multiply multiply_guard)
open RationalAlgebra (multiply_congr multiply_associative multiply_commutative)
open RationalSumConstants (multiply_one_right)
open RationalNormalForm (normalize_well_formed)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem inverse_nat_product (a b : PTm n) (ha : Γ ⊢[PRAAx] le one a)
    (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] inverseNat (a*b) ≐ multiply (inverseNat a) (inverseNat b) := by
  have z := (natCode_multiply (Γ := Γ) a b).eqSymm
  have one := (multiply_congr z (.eqRefl _)).eqTrans
    (cancel_scalar_pair a (natCode b) (inverseNat b) ha)
  have inv := one.eqTrans (inverse_nat b hb)
  refine (multiply_one_right (inverseNat (a*b)) (normalize_well_formed _ _ (Common.one_le_mul _ _ ha hb))).eqSymm.eqTrans ?_
  refine (multiply_congr (.eqRefl _) inv.eqSymm).eqTrans ?_
  refine (multiply_associative _ _ _).eqSymm.eqTrans ?_
  refine (multiply_congr ((multiply_commutative _ _).eqTrans
    (inverse_nat _ (Common.one_le_mul _ _ ha hb))) (.eqRefl _)).eqTrans ?_
  exact (multiply_commutative _ _).eqTrans (multiply_one_right _ (multiply_guard _ _))

def reciprocalWeight (a : PTm n) := embed (inverseNat a)
ipra_subst reciprocalWeight [subst_embed,subst_inverseNat]

theorem reciprocal_product (a b : PTm n) (ha : Γ ⊢[PRAAx] le one a)
    (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] reciprocalWeight (a*b) ≐
      GaussianRationalHorner.qmul (reciprocalWeight a) (reciprocalWeight b) :=
  (embed_congr (inverse_nat_product a b ha hb)).eqTrans (embed_multiply _ _)

#print axioms inverse_nat_product
#print axioms reciprocal_product

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst
