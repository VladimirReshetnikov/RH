import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingOuterOffset

/-! Compute the coefficient coordinate of the product by summing the coordinates obtained from each prefactor monomial. -/

set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthResidueSums (coordinateBody)
open Primes (prime)
open Fermat (subst_prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def outerData (p F S H P Q j l : PTm n) :=
  pairT (params p F S H P Q) (pairT j l)
ipra_subst outerData [subst_params]

def outerEntry (p F S H P Q j l i : PTm n) :=
  entry (coeff (pw p (succ H)) F (attach p F S H (exponent P i) (vector P i) Q) j) l
ipra_subst outerEntry [subst_entry,subst_coeff,subst_attach,subst_exponent,subst_vector,pw]

def outerBody : PTm 2 :=
  let x := fstT (fstT (var 1))
  let y := sndT (fstT (var 1))
  let z := sndT (var 1)
  outerEntry (fstT (fstT x)) (sndT (fstT x)) (fstT (sndT x)) (sndT (sndT x))
    (fstT y) (sndT y) (fstT z) (sndT z) (var 0)

theorem outer_body_at (p F S H P Q j l i : PTm n) :
    Γ ⊢[PRAAx] inst2 outerBody i (outerData p F S H P Q j l) ≐ outerEntry p F S H P Q j l i := by
  ipra_eval [outerData,params,outerBody,subst_outerEntry]

theorem outer_block (p F S H P Q j l i : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hl : Γ ⊢[PRAAx] lt l F) (hi : Γ ⊢[PRAAx] lt i (count P)) :
    let q := pw p (succ H)
    Γ ⊢[PRAAx] rem (ap2 (sumF (offB (coordinateBody selector vectors))) (count Q)
      (pairT (count Q*i) (pairT (pairT (product p F S H Q P) j) l))) q ≐
      rem (inst2 outerBody i (outerData p F S H P Q j l)) q := by
  intro q
  have pos := Common.pos_pw (Common.pos_of_two_le hp.andE₁) (succ H)
  have hF := le_trans (Common.one_le_succ _) hl
  have e := (outer_body_at (Γ := Γ) p F S H P Q j l i).eqTrans (coeff_at _ _ _ _ _ hl)
  refine Prf.eqTrans ?_ (rem_eq_of_eq_rem pos e).eqSymm
  unfold partialSum
  ipra_rw [count_attach] using [rem]
  refine rem_sum_congr _ _ _ _ _ pos ?_
  ipra_enter [ht] with [hp,hF,hi] using [subst_prime,subst_count,subst_product,
    subst_attach,subst_exponent,subst_vector]
  exact congrAp2 remF (outer_offset _ _ _ _ _ _ _ _ _ _ hp hF hi ht) (.eqRefl _)

theorem outer_coefficient (p F S H P Q j l : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hl : Γ ⊢[PRAAx] lt l F) :
    let q := pw p (succ H)
    Γ ⊢[PRAAx] rem (ap2 (sumF outerBody) (count P) (outerData p F S H P Q j l)) q ≐
      entry (coeff q F (product p F S H Q P) j) l := by
  intro q
  refine Prf.eqTrans ?_ (coeff_at _ _ _ _ _ hl).eqSymm
  unfold partialSum
  ipra_rw [product_count] using [rem]
  refine Prf.eqSymm (rem_block_sum _ _ _ _ _ _ _
    (pw_one_le (le_trans Common.one_le_two hp.andE₁) _) ?_)
  unfold q
  ipra_enter [hi] with [hp,hl] using [subst_prime,subst_count,subst_product,subst_outerData,pw]
  ipra_scope i sh Δ shifting [p,F,S,H,P,Q,j,l]
  exact outer_block p' F' S' H' P' Q' j' l' i hp hl hi

#print axioms outer_body_at
#print axioms outer_block
#print axioms outer_coefficient

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
