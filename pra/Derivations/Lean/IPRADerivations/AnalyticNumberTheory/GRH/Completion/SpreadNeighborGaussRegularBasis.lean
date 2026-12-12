import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborGaussRegularEntry

/-! Multiplication by the first basis vector. Both triangular
orders reduce to the same coefficient so no symmetry condition
on the supplied multiplication table is needed. -/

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

variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace Regular

theorem small {i m : PTm n} (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] (quo i m ≐ zero) ⋏ (rem i m ≐ i) :=
  div_mod_unique_at (Common.pos_of_one_le (le_trans (Common.one_le_succ _) hi))
    ((congrAdd (mul_zero _) (.eqRefl _)).eqTrans (zero_add _)).eqSymm hi

theorem basis_pair (A : Structure) (m f ℓ i j z : PTm n)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j (f*m)) :
    Γ ⊢[PRAAx] upper A m f ℓ i j z ≐ pairT (eqb ℓ (quo j m)*eqb i (rem j m)) zero := by
  refine (leading A _ _ _ _ _ _ hj).eqTrans ?_
  unfold summand constant
  have e := small hi
  ipra_rw [e.andE₁,e.andE₂,sel_one (eqb_of_eq (.eqRefl zero))]
  ipra_rcases eq_or_ne i (rem j m) as yes | no
  · ipra_rw [sel_one (eqb_of_eq yes),eqb_of_eq yes,Common.mul_one_right]
  · ipra_rw [sel_zero (eqb_of_ne no),eqb_of_ne no,mul_zero]

theorem first_upper (A : Structure) (m f ℓ i j z : PTm n)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j (f*m)) (ord : Γ ⊢[PRAAx] le i j) :
    Γ ⊢[PRAAx] entry A m f ℓ i j z ≐ signed (eqb ℓ (quo j m)*eqb i (rem j m)) zero := by
  have e := basis_pair A m f ℓ i j z hi hj
  exact (ascending A _ _ _ _ _ _ ord).eqTrans (signed_congr_parts e.fstE e.sndE)

theorem first_entry (A : Structure) (m f ℓ i j z : PTm n)
    (hf : Γ ⊢[PRAAx] le one f) (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j (f*m)) :
    Γ ⊢[PRAAx] entry A m f ℓ i j z ≐ signed (eqb ℓ (quo j m)*eqb i (rem j m)) zero := by
  ipra_rcases lt_or_le j i as h | h with [hf,hi,hj]
  · have last := le_trans hi (le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right m hf))
    have u := lt_of_lt_of_le h (le_of_lt hi)
    refine (swap A _ _ _ _ _ _).eqTrans ((first_upper A _ _ _ _ _ _ u last (le_of_lt h)).eqTrans ?_)
    have v := Common.ne_of_lt h
    ipra_rw* [(small hi).andE₂,(small u).andE₂,eqb_of_ne v,eqb_of_ne (Order.ne_symm v),mul_zero]
      using [subst_signed]
  · exact first_upper A _ _ _ _ _ _ hi hj h

end Regular

#print axioms Regular.first_entry

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSeries.Family
