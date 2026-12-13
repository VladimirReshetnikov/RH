import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadBasisShortFold

/-! Convert the product of word counts to a power of a common
column height bound. Every marking of the same diagram uses the
same exponent, the number of boxes. -/

set_option autoImplicit false
set_option maxHeartbeats 190000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadColumnBasis.Short

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (count_bound)
open LeanProofs.IPRA.Foundations.BoundedFormulas (subst_up_shift')
open LeanProofs.IPRA.Combinatorics.BinomialTheorem (congrPw)
open TerminalDiagramRadix (markingDegree subst_markingDegree diagramDegree subst_diagramDegree
  marked_column_height marked_degree_eq)
open TerminalFillingProductAction (height subst_height)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalMetric (bounded)
open GaussianCoefficientNameBounds (bounded_radius_mono_same)
open private markingHeightBody from
  IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Comparison.TerminalDiagramRadix

variable {n : ℕ} {Γ : List (Fm PTm n)}

def small (F d q : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift d) ⟶ le (sndT (entry (Syn.shift F) (var 0))) (Syn.shift q))

def heights (D d q : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift d) ⟶ le (height (entry (Syn.shift D) (var 0))) (Syn.shift q))

ipra_subst small [subst_up_shift']
ipra_subst heights [subst_up_shift']

theorem small_at (F d q j : PTm n) (h : Γ ⊢[PRAAx] small F d q) (hj : Γ ⊢[PRAAx] lt j d) :
    Γ ⊢[PRAAx] le (sndT (entry F j)) q := by
  ipra_elim h at j with [hj] using [small]

theorem power_step (F q j : PTm n) (hj : Γ ⊢[PRAAx] le (sndT (entry F j)) q)
    (ih : Γ ⊢[PRAAx] le (budget F j) (pw q (markingDegree F j))) :
    Γ ⊢[PRAAx] le (budget F (succ j)) (pw q (markingDegree F (succ j))) := by
  let m := sndT (entry F j)
  have degree : Γ ⊢[PRAAx] markingDegree F (succ j) ≐ markingDegree F j + m := by
    simpa [markingDegree,m,markingHeightBody,inst2] using sum_succ' (Γ := Γ) markingHeightBody j F
  exact le_congr (Prf.eqTrans (by ipra_ring) (budget_step F j).eqSymm)
    ((congrPw (.eqRefl q) degree).eqTrans (pw_add _ _ _)).eqSymm
    (Common.mul_le_mul ih (le_trans (count_bound m) (pw_le_pw m hj)))

theorem power (F d q : PTm n) (h : Γ ⊢[PRAAx] small F d q) :
    Γ ⊢[PRAAx] le (budget F d) (pw q (markingDegree F d)) := by
  ipra_qfind_upto d with (le (budget (Syn.shift F) (var 0))
    (pw (Syn.shift q) (markingDegree (Syn.shift F) (var 0)))) (le_QF _ _)
  · exact le_congr (prod_zero factor F).eqSymm
      ((congrPw (.eqRefl q) (sum_zero markingHeightBody F)).eqTrans (pw_zero q)).eqSymm (le_refl one)
  · ipra_step [ih,hj] with [h]
    exact power_step _ _ (var 0) (small_at _ _ _ _ h hj) ih

theorem small_marking (D d q i : PTm n) (h : Γ ⊢[PRAAx] heights D d q)
    (hi : Γ ⊢[PRAAx] lt i (TerminalReferenceGram.count D d)) :
    Γ ⊢[PRAAx] small (entry (marked D d) i) d q := by
  ipra_enter [hj] with [h,hi] using [subst_marked,TerminalReferenceGram.subst_count]
  refine le_congr (marked_column_height _ _ _ _ _ _ hi hj).eqSymm (.eqRefl _) ?_
  ipra_elim h at (var 0) with [hj] using [heights]

theorem marked_bound (D d q i j : PTm n) (h : Γ ⊢[PRAAx] heights D d q)
    (hi : Γ ⊢[PRAAx] lt i (TerminalReferenceGram.count D d))
    (hj : Γ ⊢[PRAAx] lt j (width D d)) :
    Γ ⊢[PRAAx] bounded (cell (coefficients D d) i j) (pw q (diagramDegree D d)) one := by
  have hq := power _ _ _ (small_marking D d q i h hi)
  have he := marked_degree_eq D (fstT (TerminalFillingSourceMarkingSearch.diagramMarkingSearch D d))
    d _ i hi
  exact bounded_radius_mono_same (le_refl one)
    (le_congr (.eqRefl _) (congrPw (.eqRefl q) he) hq)
    (table_bound (marked D d) _ d _ _ _ _ hi (Order.le_of_lt_succ hj))

#print axioms small_at
#print axioms power_step
#print axioms power
#print axioms small_marking
#print axioms marked_bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadColumnBasis.Short
