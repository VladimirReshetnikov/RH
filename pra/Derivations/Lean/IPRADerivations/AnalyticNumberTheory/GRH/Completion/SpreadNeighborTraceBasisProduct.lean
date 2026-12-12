import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceInterleavedFrame

/-! The leading regular block reads just a basis product
on equal summands. There is no obligation on the unused
lower triangle of the structure constants. -/

set_option autoImplicit false
set_option maxHeartbeats 250000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborObservation.Basis

open_ipra
open LeanProofs.IPRA.Analysis

open LeanProofs.IPRA.Foundations.GuardedTotalization (sel sel_zero sel_one)
open SourceCoefficientReductionSignedScalar (signed signed_zero signed_congr_parts subst_signed)
open GaussianRationalHorner (qmul qzero subst_qmul subst_qzero)
open GaussianRationalSyntheticDivision (qmul_congr qmul_zero_right)
open GaussianRationalFiniteSum (sum subst_sum)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open SpreadNeighborSeries.Family.Regular (Structure forms count subst_count)
open SpreadNeighborAdjugate (factor subst_factor)
open SpreadNeighborPartMatrix (table subst_table)
open SpreadNeighborSquareShell (trace subst_trace)
open SpreadNeighborSeries.Family.Regular (constant subst_constant)
variable {n : ℕ} {Γ : List (Fm PTm n)}

open SpreadNeighborSeries.Family.Regular (ascending leading summand swap)
open SpreadNeighborSeries.Family.Regular (entry)

def coefficient (A : Structure) (ℓ i j z : PTm n) :=
  factor (sel (eqb (monus i j) zero) (constant A ℓ i j z) (constant A ℓ j i z))
ipra_subst coefficient [subst_factor,sel,subst_constant]

variable {i j m f : PTm n}

theorem upper (A : Structure) (ℓ z : PTm n) (h : Γ ⊢[PRAAx] le i j) :
    Γ ⊢[PRAAx] coefficient A ℓ i j z ≐ factor (constant A ℓ i j z) := by
  unfold coefficient
  ipra_rw [sel_one (eqb_of_eq h)] using [subst_factor]

theorem lower (A : Structure) (ℓ z : PTm n) (h : Γ ⊢[PRAAx] lt j i) :
    Γ ⊢[PRAAx] coefficient A ℓ i j z ≐ factor (constant A ℓ j i z) := by
  have ne : Γ ⊢[PRAAx] neg (monus i j ≐ zero) := .impI (le_lt_absurd _ Prf.hyp0 h.wk)
  unfold coefficient
  ipra_rw [sel_zero (eqb_of_ne ne)] using [subst_factor]

theorem symmetric (A : Structure) (ℓ i j z : PTm n) :
    Γ ⊢[PRAAx] coefficient A ℓ i j z ≐ coefficient A ℓ j i z := by
  ipra_rcases lt_or_le i j as h | h
  · exact (upper A _ _ (le_of_lt h)).eqTrans (lower A _ _ h).eqSymm
  ipra_rcases lt_or_le j i as k | k with [h]
  · exact (lower A _ _ k).eqTrans (upper A _ _ (le_of_lt k)).eqSymm
  ipra_rw [le_antisymm k h] using [subst_coefficient]

theorem ordered (A : Structure) (ℓ z : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hj : Γ ⊢[PRAAx] lt j (f*m)) (h : Γ ⊢[PRAAx] le i j)
    (e : Γ ⊢[PRAAx] rem i m ≐ rem j m) :
    Γ ⊢[PRAAx] entry A m f ℓ i j z ≐ coefficient A ℓ (quo i m) (quo j m) z := by
  have u := Common.pos_of_one_le hm
  have a := Division.le_quo_of_mul_le u (le_trans (Division.mul_quo_le (x := i) u) h)
  refine (ascending A _ _ _ _ _ _ h).eqTrans (Prf.eqTrans ?_ (upper A _ _ a).eqSymm)
  have s := (leading A m f ℓ i _ z hj).eqTrans (sel_one (eqb_of_eq e))
  exact signed_congr_parts (congrFst s) (congrSnd s)

theorem shared (A : Structure) (ℓ z : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hi : Γ ⊢[PRAAx] lt i (f*m)) (hj : Γ ⊢[PRAAx] lt j (f*m))
    (e : Γ ⊢[PRAAx] rem i m ≐ rem j m) :
    Γ ⊢[PRAAx] entry A m f ℓ i j z ≐ coefficient A ℓ (quo i m) (quo j m) z := by
  ipra_rcases lt_or_le i j as h | h with [hm,hi,hj,e]
  · exact ordered _ _ _ hm hj (le_of_lt h) e
  exact (swap A _ _ _ _ _ _).eqTrans
    ((ordered _ _ _ hm hi h e.eqSymm).eqTrans (symmetric _ _ _ _ _))

theorem separated (A : Structure) (ℓ z : PTm n)
    (hi : Γ ⊢[PRAAx] lt i (f*m)) (hj : Γ ⊢[PRAAx] lt j (f*m))
    (e : Γ ⊢[PRAAx] neg (rem i m ≐ rem j m)) :
    Γ ⊢[PRAAx] entry A m f ℓ i j z ≐ qzero := by
  ipra_rcases lt_or_le i j as h | h with [hi,hj,e]
  · refine (ascending A _ _ _ _ _ _ (le_of_lt h)).eqTrans ?_
    have s := (leading A _ _ ℓ i _ z hj).eqTrans (sel_zero (eqb_of_ne e))
    exact (signed_congr_parts s.fstE s.sndE).eqTrans signed_zero
  refine (swap A _ _ _ _ _ _).eqTrans ((ascending A _ _ _ _ _ _ h).eqTrans ?_)
  have s := (leading A _ _ ℓ j _ z hi).eqTrans (sel_zero (eqb_of_ne (Order.ne_symm e)))
  exact (signed_congr_parts s.fstE s.sndE).eqTrans signed_zero

#print axioms shared
#print axioms separated

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborObservation.Basis
