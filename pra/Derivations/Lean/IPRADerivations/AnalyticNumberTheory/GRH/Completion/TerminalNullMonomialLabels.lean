import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMonomialDegree

/-! Multiply the original sequence of labelled cells directly. Under
the degree bound, collecting equal labels into powers gives exactly
the same code in the lifted algebra. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6600

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open HeckeColengthResidueUnitSearch (coordinateVector subst_coordinateVector)
open TerminalFillingKronecker (weightOfLabel weightedLabels subst_weightedLabels weighted_labels_body_at
  weighted_label_counts labelRange labelCounts)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def labelCellBody (w : PTm 2) : PTm 2 :=
  coordinateVector (fstT (var 1)) (inst2 (weightOfLabel w) (var 0) (sndT (var 1)))

theorem label_cell_body_at (w : PTm 2) (F A x i : PTm n) :
    Γ ⊢[PRAAx] inst2 (labelCellBody w) i (pairT F (pairT A x)) ≐
      coordinateVector F (inst2 (weightOfLabel w) i (pairT A x)) := by
  change Γ ⊢[PRAAx] Syn.subst ![i,pairT F (pairT A x)] (labelCellBody w) ≐ _
  simp only [labelCellBody,subst_inst2,subst_coordinateVector,subst_fstT,subst_sndT,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_congr (coordinateVector (var 0) (var 1) : PTm 2)
    with [fst_pair F (pairT A x),congrInst2 (weightOfLabel w) (.eqRefl i) (snd_pair F (pairT A x))]

theorem kronecker_cell_body (p F J b A i : PTm n) :
    Γ ⊢[PRAAx] inst2 (labelCellBody kroneckerBody) i (pairT F (pairT A (pairT (pw p J) b))) ≐
      coordinateVector F (kroneckerWeight p J b (entry A i)) :=
  (label_cell_body_at kroneckerBody F A _ i).eqTrans (monomial_congr F
    ((weighted_labels_body_at kroneckerBody A _ i).eqTrans (kronecker_weight_at p J b _)))

def labelProduct (w : PTm 2) (p F S H A x q : PTm n) :=
  liftedProduct (labelCellBody w) p F S H q (pairT F (pairT A x))
ipra_subst labelProduct [subst_liftedProduct]

theorem label_product (w : PTm 2) (p F S H A x q : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (low : Γ ⊢[PRAAx] lt (weightedLabels w A x q) F) :
    Γ ⊢[PRAAx] labelProduct w p F S H A x q ≐ coordinateVector F (weightedLabels w A x q) := by
  apply lifted_product_monomial (labelCellBody w) (weightOfLabel w) p F S H q _ _ hp low
  unfold monomialFactors
  ipra_enter [_hi]
  exact label_cell_body_at w _ _ _ _

theorem label_product_counts (w : PTm 2) (p F S H A b x q N : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (low : Γ ⊢[PRAAx] lt (weightedLabels w A x q) F)
    (labels : Γ ⊢[PRAAx] labelRange A q N) :
    Γ ⊢[PRAAx] labelProduct w p F S H A x q ≐ monomialPowers w p F S H (labelCounts A b q N) x N := by
  have e := weighted_label_counts w A b x q N labels
  have bound := lt_congr e.eqSymm (.eqRefl _) low
  exact (label_product w p F S H A x q hp low).eqTrans
    ((monomial_congr F e.eqSymm).eqTrans (monomial_powers w p F S H _ x N hp bound).eqSymm)

#print axioms label_cell_body_at
#print axioms kronecker_cell_body
#print axioms label_product
#print axioms label_product_counts

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
