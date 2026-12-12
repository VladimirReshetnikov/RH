import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborBoundedResidue

/-! The natural residue of a centered coordinate, valid at every
positive modulus. Its bound R also applies to the adjoint row. -/

set_option autoImplicit false
set_option maxHeartbeats 155000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborBox

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open GaussianTranslatedNonconstant (recode recode_eq)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalConjugation (point_congr point_embed)
open SourceCoefficientReductionSignedScalar (signed signed_canonical recode_code)
open SpreadNeighborScalar (plus minus)
open SpreadNeighborIntegralResidue (read)
open SpreadOrthogonalProjector (adjoint adjoint_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def coordinate (R D w i : PTm n) := digit (base R) w i + pred D*R

ipra_subst coordinate [subst_digit,subst_base]

variable {R D N a i : PTm n}

theorem span (h : Γ ⊢[PRAAx] le a (two*R)) :
    Γ ⊢[PRAAx] le (monus a R + monus R a) R := by
  ipra_rcases le_total a R as l | l with [h]
  · change _ ⊢[PRAAx] monus a R ≐ zero at l
    ipra_rw [l,zero_add]
    exact Common.monus_le_self _ _
  · change _ ⊢[PRAAx] monus R a ≐ zero at l
    ipra_rw [l,add_zero]
    apply Order.monus_le_of_le_add
    ipra_le sl h

theorem extent (R w i : PTm n) :
    Γ ⊢[PRAAx] le (magnitude (edge R w i)) R := by
  let a := digit (base R) w i
  have h : Γ ⊢[PRAAx] lt a (base R) := (div_mod_at (Common.pos_of_one_le
    (Common.one_le_succ (two*R)))).andE₂
  have e := recode_eq (Γ := Γ) _ (signed_canonical a R)
  have u : Γ ⊢[PRAAx] fstT (fstT (recode (edge R w i))) ≐ pairT (monus a R) (monus R a) :=
    (congrFst ((congrFst e).eqTrans ((fst_pair _ _).eqTrans (recode_code _)))).eqTrans (fst_pair _ _)
  unfold magnitude plus minus
  ipra_rw* [u,fst_pair,snd_pair]
  exact span (Common.le_of_lt_succ h)

theorem scalar_digit (R w i : PTm n) (hd : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] tracks (edge R w i) D (coordinate R D w i) R :=
  .andI (read hd (recode_eq _ (signed_canonical _ _))) (extent R w i)

theorem digit_column (R w : PTm n) (hd : Γ ⊢[PRAAx] le one D) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] tracks (cell (vector R N w) i zero) D (coordinate R D w i) R := by
  ipra_rw [at_zero _ _ hi] using [subst_tracks]
  exact scalar_digit _ _ _ hd

theorem digit_row (R w : PTm n) (hd : Γ ⊢[PRAAx] le one D) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] tracks (cell (adjoint (vector R N w) N N) zero i) D (coordinate R D w i) R := by
  have h : Γ ⊢[PRAAx] lt zero N := le_trans (Common.one_le_succ _) hi
  have e : Γ ⊢[PRAAx] cell (adjoint (vector R N w) N N) zero i ≐ edge R w i :=
    (adjoint_at _ _ _ _ _ hi h).eqTrans ((point_congr (at_zero R w hi)).eqTrans (point_embed _))
  ipra_rw [e] using [subst_tracks]
  exact scalar_digit _ _ _ hd

#print axioms digit_row
#print axioms digit_column

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborBox
