import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborGaussRegularDensity

/-! Linear observations of a tuple of equations. A matrix
is specified by a pointwise sum of the matrices Tℓ weighted
by Wℓ. This permits a positive trace row to be independent
of the coefficient row used for the Fourier calculation. -/

set_option autoImplicit false
set_option maxHeartbeats 250000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborObservation

open_ipra
open LeanProofs.IPRA.Analysis

open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalPowerAlgebra (qmul_commutative commute_nested)
open GaussianReciprocalHorner (qmul_associative)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalFiniteSum (sum subst_sum termsEqual multiply_body_at sum_multiply)
open GaussianRationalFubini (row column row_entry column_entry row_sum_at column_sum_at)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalMatrixFiniteSums (scalarBody scalarData subst_scalarData scalar_body_at)
open GaussianRationalRightMapRank (rightMap subst_rightMap right_map_cell)
open SpreadNeighborSquareShell (trace subst_trace value subst_value)
variable {n : ℕ} {Γ : List (Fm PTm n)}

def pos (i j z : PTm n) := pairT (pairT i j) z
def grid (X d z : PTm n) := pairT (pairT X d) z

def body (T W : PTm 2) : PTm 2 :=
  let z := sndT (var 1)
  let u := fstT (var 1)
  qmul (inst2 W (var 0) z) (cell (inst2 T (var 0) z) (fstT u) (sndT u))

def combination (T W : PTm 2) (f z i j : PTm n) := sum (body T W) f (pos i j z)

def line (T W : PTm 2) (O d f z i : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift d) ⟶ cell (Syn.shift O) (Syn.shift i) (var 0) ≐
    combination T W (Syn.shift f) (Syn.shift z) (Syn.shift i) (var 0))

def observes (T W : PTm 2) (O d f z : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift d) ⟶ line T W (Syn.shift O) (Syn.shift d) (Syn.shift f) (Syn.shift z) (var 0))

def lifted (W : PTm 2) : PTm 2 := inst2 W (var 0) (sndT (var 1))

ipra_subst pos
ipra_subst grid
ipra_subst combination [subst_sum,subst_pos]
ipra_subst line [subst_cell,subst_combination,Syn.subst_shift,Syn.shift_subst]
ipra_subst observes [subst_line,Syn.subst_shift,Syn.shift_subst]

theorem body_at (T W : PTm 2) (ℓ z i j : PTm n) :
    Γ ⊢[PRAAx] inst2 (body T W) ℓ (pos i j z) ≐ qmul (inst2 W ℓ z) (cell (inst2 T ℓ z) i j) := by
  change Γ ⊢[PRAAx] Syn.subst ![ℓ,pos i j z] (body T W) ≐ _
  simp only [body,pos,subst_inst2,subst_qmul,subst_cell,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_rw* [snd_pair,fst_pair] using [subst_qmul,subst_cell]

theorem lifted_at (W : PTm 2) (ℓ X d z : PTm n) :
    Γ ⊢[PRAAx] inst2 (lifted W) ℓ (grid X d z) ≐ inst2 W ℓ z := by
  ipra_eval [lifted,grid]
  exact congrInst2 W (.eqRefl _) (snd_pair _ _)

theorem read {T W : PTm 2} {O d f z i j : PTm n} (e : Γ ⊢[PRAAx] observes T W O d f z)
    (hi : Γ ⊢[PRAAx] lt i d) (hj : Γ ⊢[PRAAx] lt j d) :
    Γ ⊢[PRAAx] cell O i j ≐ combination T W f z i j := by
  have a : Γ ⊢[PRAAx] line T W O d f z i := by ipra_elim e at i with [hi] using [subst_line]
  ipra_elim a at j with [hj] using [subst_cell,subst_combination]

#print axioms body_at

#print axioms read

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborObservation
