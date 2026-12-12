import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborPartMatrix
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborDualBasis

/-! Dual lifts from the transposed cleared inverse. Apply a modular
right inverse of the trace matrix to each column. This gives actual
integral columns, with the prescribed trace against every basis
vector. Membership in the marked local lines is a separate test. -/

set_option autoImplicit false
set_option maxHeartbeats 190000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborLiftMatrix

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianTranslatedNonconstant (recode recode_eq)
open SourceCoefficientReductionSignedScalar (signed subst_signed signed_canonical recode_code)
open SpreadNeighborIntegral (integer subst_integer integral subst_integral column subst_column)
open SpreadNeighborNumerator (integer_of_signed)
open SpreadNeighborIntegralBasis (Basis shape subst_shape subst_data)
open SpreadNeighborPartMatrix (table subst_table at_cell tests)
open SpreadNeighborClearing (clear subst_clear subst_check)
open SpreadNeighborDualBasis (inverse subst_inverse dual lifted)
open SpreadNeighborScalar (residue subst_residue)
open SpreadNeighborResidueMatrix (linear subst_linear entry)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def transpose : PTm 2 :=
  let z := sndT (var 1)
  clear (cell (fstT z) (var 0) (fstT (var 1))) (sndT z)

def cleared (G N D : PTm n) := table transpose N (pairT G D)

def body (V : PTm 2) : PTm 2 :=
  let z := sndT (var 1)
  let x := sndT (sndT z)
  signed (linear V (fstT z) (fstT (sndT z)) (pairT (fstT (var 1)) (fstT x)) (sndT x) (var 0)) zero

def lift (V : PTm 2) (N D y X : PTm n) := table (body V) N (pairT N (pairT D (pairT y X)))

ipra_subst cleared [subst_table]
ipra_subst lift [subst_table]

variable {V : PTm 2} {N D j t : PTm n}

theorem nat_residue (a D : PTm n) : Γ ⊢[PRAAx] residue (signed a zero) D ≐ a := by
  have e := recode_eq (Γ := Γ) _ (signed_canonical a zero)
  have parts : Γ ⊢[PRAAx] fstT (fstT (recode (signed a zero))) ≐ pairT (monus a zero) (monus zero a) :=
    (congrFst ((congrFst e).eqTrans ((fst_pair _ _).eqTrans (recode_code _)))).eqTrans (fst_pair _ _)
  unfold residue SpreadNeighborScalar.plus SpreadNeighborScalar.minus
  ipra_rw* [parts,fst_pair,snd_pair,monus_zero,zero_monus,mul_zero,add_zero]

theorem cleared_at (G D : PTm n) (hj : Γ ⊢[PRAAx] lt j N) (ht : Γ ⊢[PRAAx] lt t N) :
    Γ ⊢[PRAAx] cell (cleared G N D) j t ≐ clear (cell G t j) D := by
  refine (at_cell transpose _ hj ht).eqTrans ?_
  ipra_eval [transpose,subst_clear,subst_cell]

theorem lift_at (V : PTm 2) (D y X : PTm n) (hj : Γ ⊢[PRAAx] lt j N) (ht : Γ ⊢[PRAAx] lt t N) :
    Γ ⊢[PRAAx] cell (lift V N D y X) j t ≐ signed (linear V N D (pairT j y) X t) zero := by
  refine (at_cell (body V) _ hj ht).eqTrans ?_
  ipra_eval [body,subst_signed,subst_linear]

theorem integral_lift (V : PTm 2) (N D y X : PTm n) :
    Γ ⊢[PRAAx] integral (lift V N D y X) N := by
  ipra_enter [hj,ht] using [subst_integer,subst_cell,subst_lift]
  ipra_rw [lift_at _ _ _ _ hj ht] using [subst_integer]
  exact integer_of_signed (recode_eq _ (signed_canonical _ _))

theorem column_lift (V : PTm 2) (D y X : PTm n) (ht : Γ ⊢[PRAAx] lt t N) :
    Γ ⊢[PRAAx] lifted V N D y X (lift V N D y X) t := by
  ipra_enter [hj] with [ht] using [subst_lift,subst_cell,subst_residue,subst_linear]
  ipra_rw [lift_at _ _ _ _ hj ht,nat_residue] using [subst_residue]

theorem reads {B : Basis} {i f y G : PTm n} (hD : Γ ⊢[PRAAx] le one D)
    (hb : Γ ⊢[PRAAx] shape B N D y) (v : Γ ⊢[PRAAx] inverse B V i f N D y)
    (g : Γ ⊢[PRAAx] integral (cleared G N D) N) :
    Γ ⊢[PRAAx] tests B D i f N y G (lift V N D y (cleared G N D)) := by
  ipra_enter [ht,hj] with [hD,hb,v,g] using [subst_lift,subst_cleared,subst_cell,subst_data,
    subst_column,subst_inverse,subst_integral,subst_shape,subst_check]
  refine .andI ?_ ?_
  · have h := entry g hj ht
    ipra_rw [cleared_at _ _ hj ht] at h using [subst_integer]
    exact h
  · have h := dual hD hb v (column_lift V _ _ (cleared (Syn.shift (Syn.shift G))
      (Syn.shift (Syn.shift N)) (Syn.shift (Syn.shift D))) ht) hj
    ipra_rw [cleared_at _ _ hj ht] at h using [subst_residue]
    exact h.eqSymm

#print axioms reads
#print axioms integral_lift

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborLiftMatrix
