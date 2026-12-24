import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.NaturalProducts
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalIndicatorWeight
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalWeightedDominance

/-! # A lower bound supported on two indices

At either distinguished index both terms equal the same weighted
square. At all other indices the mixed term is dominated by the first
term. Keeping the two indicators separate allows summation over the
whole interval. -/

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 10000

namespace LeanProofs.IPRA.Analysis.RationalTwoPointBound

open_ipra
open RationalAlgebra (add_congr add_commutative multiply_associative multiply_congr)
open RationalArgmin (rationalLE rationalLE_congr eq_le)
open RationalArithmetic (add multiply negative subst_add subst_multiply multiply_guard)
open RationalDivision (multiply_one_left multiply_zero_left rationalEq_of_eq)
open RationalGaussianEmbedding (scalarZero)
open RationalIndicatorWeight (indicator_zero indicator_one)
open RationalIntegerNormalization (integerCode subst_integerCode)
open RationalNaturalProducts (multiply_split_nat)
open RationalNormalForm (wellFormed normalize_fixed_point normalize_well_formed)
open RationalSignedInteger (natCode natCode_congr)
open RationalSumZero (add_zero_right)
open RationalWeightedDominance (weighted_nonneg)

variable {n : ℕ} {Γ : List (Fm PTm n)} {i j u C x y A M L : PTm n}

def charge (i j u C : PTm n) :=
  add (multiply (integerCode (ZT.ofNat (eqb u i))) C)
    (multiply (integerCode (ZT.ofNat (eqb u j))) C)
ipra_subst charge [subst_add,subst_multiply,subst_integerCode,ZT.subst_ofNat,subst_eqb]

private theorem charge_left (hij : Γ ⊢[PRAAx] neg (i ≐ j)) (hi : Γ ⊢[PRAAx] u ≐ i)
    (hc : Γ ⊢[PRAAx] wellFormed C) : Γ ⊢[PRAAx] charge i j u C ≐ C := by
  have hj : Γ ⊢[PRAAx] neg (u ≐ j) := .impI (hij.wk.impE (hi.wk.eqSymm.eqTrans .hyp0))
  exact ipra_chain [
    add_congr (multiply_congr (indicator_one hi) (.eqRefl C))
      (multiply_congr (indicator_zero hj) (.eqRefl C)),
    add_congr ((multiply_one_left C).eqTrans (normalize_fixed_point C hc)) (multiply_zero_left C),
    add_zero_right C hc]

theorem charge_of_hit (hij : Γ ⊢[PRAAx] neg (i ≐ j))
    (hit : Γ ⊢[PRAAx] (u ≐ i) ⋎ (u ≐ j))
    (hc : Γ ⊢[PRAAx] wellFormed C) : Γ ⊢[PRAAx] charge i j u C ≐ C := by
  ipra_cases hit as [hi,hj] with [hij,hc]
  · exact charge_left hij hi hc
  · exact (add_commutative _ _).eqTrans (charge_left (Order.ne_symm hij) hj hc)

theorem charge_of_miss (C : PTm n) (hi : Γ ⊢[PRAAx] neg (u ≐ i))
    (hj : Γ ⊢[PRAAx] neg (u ≐ j)) : Γ ⊢[PRAAx] charge i j u C ≐ scalarZero :=
  ipra_chain [
    add_congr (multiply_congr (indicator_zero hi) (.eqRefl C))
      (multiply_congr (indicator_zero hj) (.eqRefl C)),
    add_congr (multiply_zero_left C) (multiply_zero_left C),
    add_zero_right scalarZero (normalize_well_formed _ _ (le_refl one))]

theorem pointwise_of_hit (hij : Γ ⊢[PRAAx] neg (i ≐ j))
    (hit : Γ ⊢[PRAAx] (u ≐ i) ⋎ (u ≐ j)) (hm : Γ ⊢[PRAAx] M ≐ A)
    (hl : Γ ⊢[PRAAx] multiply y L ≐ multiply x A) :
    Γ ⊢[PRAAx] rationalLE (charge i j u (multiply (natCode two) (multiply (multiply x x) A)))
      (add (multiply (multiply x x) M) (multiply x (multiply y L))) := by
  let t := multiply (multiply x x) A
  have unit := (multiply_one_left (Γ := Γ) t).eqTrans (normalize_fixed_point t (multiply_guard _ _))
  refine eq_le (rationalEq_of_eq ?_)
  exact ipra_chain [
    charge_of_hit hij hit (multiply_guard (natCode two) t),
    multiply_congr (natCode_congr (succ_eq_add_one one)) (.eqRefl t),
    multiply_split_nat t one one, add_congr unit unit,
    add_congr (multiply_congr (.eqRefl _) hm.eqSymm)
      ((multiply_associative x x A).eqTrans (multiply_congr (.eqRefl x) hl.eqSymm))]

theorem pointwise_of_miss (A : PTm n) (hi : Γ ⊢[PRAAx] neg (u ≐ i))
    (hj : Γ ⊢[PRAAx] neg (u ≐ j)) (hxy : Γ ⊢[PRAAx] rationalLE (multiply y y) (multiply x x))
    (lo : Γ ⊢[PRAAx] rationalLE (negative M) L) (upper : Γ ⊢[PRAAx] rationalLE L M) :
    Γ ⊢[PRAAx] rationalLE (charge i j u (multiply (natCode two) (multiply (multiply x x) A)))
      (add (multiply (multiply x x) M) (multiply x (multiply y L))) :=
  rationalLE_congr (charge_of_miss _ hi hj).eqSymm (add_congr (.eqRefl _) (multiply_associative x y L))
    (weighted_nonneg hxy lo upper)

theorem pointwise (hij : Γ ⊢[PRAAx] neg (i ≐ j))
    (hit : Γ ⊢[PRAAx] ((u ≐ i) ⋎ (u ≐ j)) ⟶ (M ≐ A) ⋏ (multiply y L ≐ multiply x A))
    (miss : Γ ⊢[PRAAx] neg (u ≐ i) ⟶ neg (u ≐ j) ⟶
      rationalLE (multiply y y) (multiply x x) ⋏ rationalLE (negative M) L ⋏ rationalLE L M) :
    Γ ⊢[PRAAx] rationalLE (charge i j u (multiply (natCode two) (multiply (multiply x x) A)))
      (add (multiply (multiply x x) M) (multiply x (multiply y L))) := by
  ipra_cases eq_or_ne u i as [hi,ni] with [hij,hit,miss]
  · have h := hit.impE (.orI₁ hi)
    exact pointwise_of_hit hij (.orI₁ hi) h.andE₁ h.andE₂
  · ipra_cases eq_or_ne u j as [hj,nj] with [hij,hit,miss,ni]
    · have h := hit.impE (.orI₂ hj)
      exact pointwise_of_hit hij (.orI₂ hj) h.andE₁ h.andE₂
    · have h := (miss.impE ni).impE nj
      exact pointwise_of_miss A ni nj h.andE₁ h.andE₂.andE₁ h.andE₂.andE₂

#print axioms charge_of_hit
#print axioms charge_of_miss
#print axioms pointwise_of_hit
#print axioms pointwise_of_miss
#print axioms pointwise

end LeanProofs.IPRA.Analysis.RationalTwoPointBound
