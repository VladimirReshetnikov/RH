import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexThetaShared
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexThetaStored

/-! # The shared response and the rectangular support table

In each class use the same translated response and group projection
across the selected columns. The varying supports form one rectangular
table of addresses. Decoding it as a whole gives the same polynomials
as collecting the support vectors of the decoded packets. -/

set_option autoImplicit false
set_option maxHeartbeats 280000
set_option maxRecDepth 12500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open TerminalThetaPolynomial (support group response shared shared_at supports supports_at
  subst_shared subst_supports subst_group)

variable {n : ℕ} {Γ : List (Fm PTm n)} {P c t k r : PTm n}

private theorem primary_shifts (L m U N G X : PTm n) :
    Γ ⊢[PRAAx] fstT (primary L m U N G X) ≐ shifts L m U N G X :=
  fst_pair _ _

theorem same_shifts (L m N G X : PTm n) {U V : PTm n}
    (h : Γ ⊢[PRAAx] fstT U ≐ fstT V) :
    Γ ⊢[PRAAx] shifts L m U N G X ≐ shifts L m V N G X := by
  refine list_ext _ _ _ _ _ ?_
  unfold sameList
  ipra_enter [hi] with [h] using [subst_shifts]
  ipra_scope i sh Δ shifting [L,m,N,G,X,U,V]
  ipra_rw [shift_lookup L' m' U' N' G' X' i hi,shift_lookup L' m' V' N' G' X' i hi]
  unfold response
  ipra_rw [entry_congr h (.eqRefl i)]

private theorem same_primary (L m U V N G X : PTm n)
    (e : Γ ⊢[PRAAx] fstT U ≐ fstT V ⋏ group U ≐ group V) :
    Γ ⊢[PRAAx] fstT (primary L m U N G X) ≐ fstT (primary L m V N G X) ⋏
      group (primary L m U N G X) ≐ group (primary L m V N G X) := by
  refine .andI ?_ ?_
  · exact (primary_shifts L m U N G X).eqTrans
      ((same_shifts L m N G X e.andE₁).eqTrans (primary_shifts L m V N G X).eqSymm)
  · ipra_rw [primary_group L m U N G X, primary_group L m V N G X,e.andE₂]

private theorem change_packets (L m U V N G X : PTm n) {A B : PTm n}
    (ha : Γ ⊢[PRAAx] A ≐ primary L m U N G X)
    (hb : Γ ⊢[PRAAx] B ≐ primary L m V N G X)
    (e : Γ ⊢[PRAAx] fstT U ≐ fstT V ⋏ group U ≐ group V) :
    Γ ⊢[PRAAx] fstT A ≐ fstT B ⋏ group A ≐ group B := by
  ipra_rw [ha,hb] using [subst_group]
  exact same_primary _ _ _ _ _ _ _ e

theorem shared_algebraic (L m N G X : PTm n) (ht : Γ ⊢[PRAAx] lt t c)
    (hr : Γ ⊢[PRAAx] le r k) (src : Γ ⊢[PRAAx] shared P t r) :
    Γ ⊢[PRAAx] shared (algebraic L m P c N k G X r) t r := by
  unfold shared
  ipra_enter [hj] with [ht,hr,src] using [subst_algebraic,subst_shared,subst_group,subst_cell]
  ipra_scope j sh Δ shifting [r,L,m,P,t,N,G,X,c,k]
  have first : Δ ⊢[PRAAx] lt zero r' := lt_of_le_of_lt (zero_le _) hj
  exact change_packets L' m' (cell P' t' j) (cell P' t' zero) N' G' X'
    (selected_column L' m' P' c' N' k' G' X' r' t' j ht hj hr)
    (selected_column L' m' P' c' N' k' G' X' r' t' zero ht first hr) (shared_at src hj)

theorem supports_algebraic (L m N G X : PTm n) (P : PTm n)
    (ht : Γ ⊢[PRAAx] lt t c) (hr : Γ ⊢[PRAAx] le r k) :
    Γ ⊢[PRAAx] supports (algebraic L m P c N k G X r) t X r ≐
      coefficients L m (supports P t X r) X r := by
  refine table_ext _ _ _ _ _ _ ?_
  unfold sameCells sameList
  ipra_enter [hi,hj] with [ht,hr] using [subst_supports,subst_algebraic,subst_coefficients]
  ipra_scope [i,j] sh Δ shifting [L,m,P,t,N,G,X,r,c,k]
  refine (supports_at (algebraic L' m' P' c' N' k' G' X' r') t' hi hj).eqTrans
    (Prf.eqTrans ?_ (raw_at L' m' (supports P' t' X' r') _ _ _ _ hi hj).eqSymm)
  ipra_rw [selected_column L' m' P' c' N' k' G' X' r' t' j ht hj hr,primary_support L' m' (cell P' t' j) N' G' X'] using [subst_cell, TerminalThetaPolynomial.subst_support]
  refine (raw_at L' m' (support (cell P' t' j)) X' one i zero hi (le_refl one)).eqTrans ?_
  unfold raw
  ipra_rw [supports_at P' t' hi hj]

#print axioms same_shifts
#print axioms shared_algebraic
#print axioms supports_algebraic

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample
