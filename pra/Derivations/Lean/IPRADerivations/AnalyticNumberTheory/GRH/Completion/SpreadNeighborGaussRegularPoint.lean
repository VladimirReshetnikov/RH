import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborGaussRegularTable

/-! The point p·e₀ lies in the radius-p box. Its first
digit in base 2p+1 is 2p, and the other digits are p. This
works even at p=0. The centered residues are computed before
any choice of conductor. -/

set_option autoImplicit false
set_option maxHeartbeats 250000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSeries.Family

open_ipra
open LeanProofs.IPRA.Analysis

open LeanProofs.IPRA.Foundations.GuardedTotalization (sel sel_zero sel_one)
open SourceCoefficientReductionSignedScalar (signed subst_signed signed_congr_parts signed_zero)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open SpreadNeighborPartMatrix (table subst_table at_cell)
open SpreadNeighborSquareShell (trace subst_trace)
open SpreadNeighborAdjugate (factor subst_factor)
open SpreadNeighborIntegral (integer integral subst_integer subst_integral)
open LeanProofs.IPRA.Foundations.ConstantRadixPacking (packed packed_lt packed_digit subst_packed)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open SpreadNeighborBox (base subst_base vector subst_vector edge subst_edge
  dotBody dot_at outerBody outer_at quadratic subst_quadratic residue_body_at subst_packing)
open SpreadNeighborScalar (residue subst_residue)

variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace Regular

def places : PTm 2 := eqb zero (var 0)*var 1+var 1
def witness (d p : PTm n) := packed places d p (base p)
ipra_subst witness [subst_packed,subst_base]

theorem places_at (i p : PTm n) :
    inst2 places i p = eqb zero i*p+p := by
  simp only [places,inst2,subst_eqb,PTm.subst_zero,PTm.subst_mul,PTm.subst_add,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]

theorem valid (d p : PTm n) :
    Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift d) ⟶
      lt (inst2 places (var 0) (Syn.shift p)) (Syn.shift (base p))) := by
  ipra_enter [_hi] using [subst_base]
  rw [places_at]
  unfold base
  ipra_rcases eq_or_ne zero (var 0 : PTm (n+1)) as h | h
  · ipra_rw [eqb_of_eq h,one_mul]
    ipra_le!
  · ipra_rw [eqb_of_ne h,zero_mul]
    ipra_le!

theorem witness_bound (d p : PTm n) :
    Γ ⊢[PRAAx] lt (witness d p) (pw (base p) d) :=
  packed_lt _ _ _ _ (valid _ _)

theorem read (d p i : PTm n) (hi : Γ ⊢[PRAAx] lt i d) :
    Γ ⊢[PRAAx] digit (base p) (witness d p) i ≐ eqb zero i*p+p := by
  rw [← places_at]
  exact packed_digit _ _ _ _ _ (valid _ _) hi

theorem centered (d p q i : PTm n) (hq : Γ ⊢[PRAAx] le one q) (hi : Γ ⊢[PRAAx] lt i d) :
    Γ ⊢[PRAAx] rem (SpreadNeighborBox.coordinate p q (witness d p) i) q ≐ rem (eqb zero i*p) q := by
  have s := Common.pos_of_one_le hq
  unfold SpreadNeighborBox.coordinate
  ipra_rw [read _ _ _ hi]
  refine (congrAp2 remF (show Γ ⊢[PRAAx] eqb zero i*p+p+pred q*p ≐ eqb zero i*p+q*p from ?_)
    (.eqRefl _)).eqTrans (rem_add_mul' s)
  ipra_rw [s,pred_succ]
  ipra_ring

#print axioms witness_bound

end Regular

#print axioms Regular.centered

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSeries.Family
