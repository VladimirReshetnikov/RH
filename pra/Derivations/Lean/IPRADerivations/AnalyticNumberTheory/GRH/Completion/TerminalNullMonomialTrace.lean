import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMonomialLabels

/-! Evaluate the nested product along the actual retained trace of a
supported filling degree. The inside product follows the determinant
word in column order. The outside product follows the reverse trace. -/

set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open HeckeColengthResidueUnitSearch (coordinateVector)
open TerminalFillingSupportTrace (coefficientSupported)
open TerminalFillingTraceLabelCounts (factorLabels subst_factorLabels factorHeight subst_factorHeight
  traceLabelWeightSum subst_traceLabelWeightSum traceLabelsBound traceHeightSum degreeCounts
  weighted_degree_of_supported_filling)
open private weight_body_at from
  IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Filling.TerminalFillingTraceLabelCounts
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def traceListData (p F S H A b d j x : PTm n) :=
  pairT (pairT (pairT p F) (pairT S H)) (pairT (pairT A b) (pairT (pairT d j) x))
ipra_subst traceListData

def traceListBody (w : PTm 2) : PTm 2 :=
  let q := fstT (fstT (var 1))
  let z := sndT (fstT (var 1))
  let r := fstT (sndT (var 1))
  let t := sndT (sndT (var 1))
  let d := fstT (fstT t)
  labelProduct w (fstT q) (sndT q) (fstT z) (sndT z)
    (factorLabels (fstT r) (sndT r) d (sndT (fstT t)) (var 0)) (sndT t)
    (factorHeight (fstT r) d (var 0))

theorem trace_list_body_at (w : PTm 2) (p F S H A b d j x k : PTm n) :
    Γ ⊢[PRAAx] inst2 (traceListBody w) k (traceListData p F S H A b d j x) ≐
      labelProduct w p F S H (factorLabels A b d j k) x (factorHeight A d k) := by
  ipra_eval [traceListBody,traceListData,subst_labelProduct,subst_factorLabels,subst_factorHeight]

def traceLabelProduct (w : PTm 2) (p F S H A b d j x : PTm n) :=
  liftedProduct (traceListBody w) p F S H d (traceListData p F S H A b d j x)
ipra_subst traceLabelProduct [subst_liftedProduct,subst_traceListData]

private theorem term_low {g : PTm 2} {d x i v F : PTm n}
    (bound : Γ ⊢[PRAAx] lt (ap2 (sumF g) d x) F) (hi : Γ ⊢[PRAAx] lt i d)
    (read : Γ ⊢[PRAAx] inst2 g i x ≐ v) : Γ ⊢[PRAAx] lt v F :=
  lt_congr read (.eqRefl _) (lt_of_le_of_lt (sum_term_le g hi) bound)

theorem trace_label_product (w : PTm 2) (p F S H A b d j x : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (low : Γ ⊢[PRAAx] lt (traceLabelWeightSum w A b d j x d) F) :
    Γ ⊢[PRAAx] traceLabelProduct w p F S H A b d j x ≐
      coordinateVector F (traceLabelWeightSum w A b d j x d) := by
  apply lifted_product_monomial (traceListBody w) _ p F S H d _ _ hp low
  unfold monomialFactors
  ipra_enter [hk] with [hp,low] using [Fermat.subst_prime,subst_traceListData,
    subst_traceLabelWeightSum,TerminalFillingTraceLabelCounts.subst_weightData]
  ipra_scope k sh Δ shifting [p,F,S,H,A,b,d,j,x]
  have read := weight_body_at (Γ := Δ) w A' b' d' j' x' k
  have fits := term_low low hk read
  exact (trace_list_body_at w p' F' S' H' A' b' d' j' x' k).eqTrans
    ((label_product w p' F' S' H' _ x' _ hp fits).eqTrans (monomial_congr F' read.eqSymm))

theorem trace_product_degree (p F S H J A d T N j : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le (pw p J * pw (succ T) N) F)
    (support : Γ ⊢[PRAAx] coefficientSupported A (succ T) d j)
    (labels : Γ ⊢[PRAAx] traceLabelsBound A (succ T) d j N)
    (radix : Γ ⊢[PRAAx] le (traceHeightSum A d d) T) :
    Γ ⊢[PRAAx] traceLabelProduct kroneckerBody p F S H A (succ T) d j (pairT (pw p J) (succ T)) ≐
      degreeProduct p F S H J (succ T) N j := by
  have pos := le_trans Common.one_le_two hp.andE₁
  have digits := degree_digit_range (Γ := Γ) (succ T) N j (Common.one_le_succ T)
  have low := lt_of_lt_of_le (kronecker_lt p J _ _ N pos digits) hF
  have e := weighted_degree_of_supported_filling kroneckerBody A d j N T (pairT (pw p J) (succ T))
    support labels radix
  have fits := lt_congr e (.eqRefl _) low
  exact (trace_label_product kroneckerBody p F S H A (succ T) d j _ hp fits).eqTrans
    ((monomial_congr F e.eqSymm).eqTrans (kronecker_product p F S H J _ _ N hp low).eqSymm)

#print axioms trace_list_body_at
#print axioms trace_label_product
#print axioms trace_product_degree

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
