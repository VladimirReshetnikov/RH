import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullDegreeMarkDecode

/-! If a product hits the target block, its factors have the exact combined
degree and their ordinary exponents add without a carry. -/

set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.DegreeMark

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Probability.ProductPower (dg)
open TerminalFillingKronecker (totalDegree substitutedExponent merge_counts_total_degree
  merge_counts_exponent)
open TerminalFillingKronecker (merged_counts_at)
open TerminalFillingTraceLabelCounts (degreeCounts)
open MinorSubst (degreeWord)
open MonomialValue (monomial monomial_product)
open GaussianRationalHorner (qmul)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem address_add (d R k l e f : PTm n) :
    Γ ⊢[PRAAx] address d R k e + address d R l f ≐ address d R (k+l) (e+f) := by
  unfold address
  ipra_ring

theorem marked_split (d U A B i : PTm n) (hi : Γ ⊢[PRAAx] lt i (pw (succ d) U))
    (eq : Γ ⊢[PRAAx] marked d U A + marked d U B ≐ readIndex d U i) :
    Γ ⊢[PRAAx] totalDegree A U + totalDegree B U ≐ d ⋏
      substitutedExponent A (succ d) U + substitutedExponent B (succ d) U ≐ i := by
  have h := marked_hit _ _ _ _ hi ((marked_merge _ _ _ _).eqTrans eq)
  exact .andI ((merge_counts_total_degree _ _ _).eqSymm.eqTrans h.andE₁)
    ((merge_counts_exponent _ _ _ _).eqSymm.eqTrans h.andE₂)

theorem marked_sum_digit (d U A B i j : PTm n) (hi : Γ ⊢[PRAAx] lt i (pw (succ d) U))
    (eq : Γ ⊢[PRAAx] marked d U A + marked d U B ≐ readIndex d U i)
    (hj : Γ ⊢[PRAAx] lt j U) :
    Γ ⊢[PRAAx] dg (succ d) j i ≐ entry A j + entry B j := by
  exact (marked_digit _ _ _ _ _ hi ((marked_merge _ _ _ _).eqTrans eq) hj).eqTrans
    (merged_counts_at _ _ _ _ hj)

theorem marked_product (w d U A B i : PTm n) (hi : Γ ⊢[PRAAx] lt i (pw (succ d) U))
    (eq : Γ ⊢[PRAAx] marked d U A + marked d U B ≐ readIndex d U i) :
    Γ ⊢[PRAAx] monomial w (succ d) U i ≐
      qmul (monomial w (succ d) U (substitutedExponent A (succ d) U))
        (monomial w (succ d) U (substitutedExponent B (succ d) U)) := by
  have h := marked_split _ _ _ _ _ hi eq
  exact (MonomialValue.monomial_congr h.andE₂.eqSymm).eqTrans
    (monomial_product _ _ _ _ _ (le_congr h.andE₁.eqSymm (.eqRefl _) (le_refl d)))

theorem packed_product (w d U k l e f i : PTm n)
    (he : Γ ⊢[PRAAx] degreeWord d U e k) (hf : Γ ⊢[PRAAx] degreeWord d U f l)
    (hi : Γ ⊢[PRAAx] lt i (pw (succ d) U))
    (eq : Γ ⊢[PRAAx] address d (pw (succ d) U) k e + address d (pw (succ d) U) l f ≐ readIndex d U i) :
    Γ ⊢[PRAAx] monomial w (succ d) U i ≐
      qmul (monomial w (succ d) U e) (monomial w (succ d) U f) := by
  have a : Γ ⊢[PRAAx] marked d U (degreeCounts (succ d) e U) ≐ address d (pw (succ d) U) k e :=
    congrAdd he.andE₁ (congrMul he.andE₂ (.eqRefl _))
  have b : Γ ⊢[PRAAx] marked d U (degreeCounts (succ d) f U) ≐ address d (pw (succ d) U) l f :=
    congrAdd hf.andE₁ (congrMul hf.andE₂ (.eqRefl _))
  exact (marked_product w _ _ _ _ _ hi ((congrAdd a b).eqTrans eq)).eqTrans
    (GaussianRationalSyntheticDivision.qmul_congr (MonomialValue.monomial_congr he.andE₁) (MonomialValue.monomial_congr hf.andE₁))

#print axioms address_add
#print axioms marked_split
#print axioms marked_sum_digit
#print axioms marked_product
#print axioms packed_product

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.DegreeMark
