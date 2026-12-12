import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborAutomorphismList

/-! The dual frame supplies an identity matrix without any search.
When all trace forms have canonical entries this is an integral
automorphism. Consequently the computed group order is positive. -/

set_option autoImplicit false
set_option maxHeartbeats 330000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborIdentity

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open GaussianRationalRightInverseRank (identityCells subst_identityCells)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (delta subst_delta delta_canonical)
open GaussianRationalConjugation (point_congr point_canonical)
open GaussianTranslatedNonconstant (recode subst_recode recode_eq recode_congr)
open SourceCoefficientReductionSignedScalar (signed_zero signed_one)
open SpreadMatrixTrace (same subst_same chain pre star flip reverse_product)
open SpreadInducedAction (identity_at right_at)
open SpreadOrthogonalProjector (adjoint adjoint_at subst_adjoint involution)
open SpreadNeighborLattice (isometry)
open SpreadNeighborTraceForm (pull subst_pull)
open SpreadNeighborIntegral (integral subst_integer subst_integralRow)
open SpreadNeighborFiniteGroup (Frames metric)
open SpreadNeighborAutomorphismList (order order_at)
open SpreadNeighborShellProgram (Parameters parameters)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def row (A N i : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶ recode (cell (Syn.shift A) (Syn.shift i) (var 0)) ≐
    cell (Syn.shift A) (Syn.shift i) (var 0))

def normal (A N : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶ row (Syn.shift A) (Syn.shift N) (var 0))

def regular (T : PTm 2) (M N t : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift M) ⟶
    normal (inst2 T (var 0) (pairT zero (Syn.shift t))) (Syn.shift N))

ipra_subst row [Syn.subst_shift,Syn.shift_subst,subst_recode,subst_cell]
ipra_subst normal [Syn.subst_shift,Syn.shift_subst,subst_row]
ipra_subst regular [Syn.subst_shift,Syn.shift_subst,subst_normal]

variable {I A N M i j t : PTm n} {T : PTm 2}

theorem entry (h : Γ ⊢[PRAAx] normal A N)
    (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] recode (cell A i j) ≐ cell A i j := by
  have a : Γ ⊢[PRAAx] row A N i := by ipra_elim h at i with [hi] using [subst_row]
  ipra_elim a at j with [hj] using [subst_recode,subst_cell]

theorem double (h : Γ ⊢[PRAAx] normal A N) :
    Γ ⊢[PRAAx] same (adjoint (adjoint A N N) N N) A N N := by
  ipra_enter [hi,hj] with [h] using [subst_normal,subst_adjoint,subst_cell]
  exact (adjoint_at _ _ _ _ _ hj hi).eqTrans
    ((point_congr (adjoint_at _ _ _ _ _ hi hj)).eqTrans ((involution _).eqTrans (entry h hi hj)))

theorem right (u : Γ ⊢[PRAAx] identityCells I N) (h : Γ ⊢[PRAAx] normal A N) :
    Γ ⊢[PRAAx] same (rightMap A I N N N) A N N := by
  ipra_enter [hi,hj] with [u,h] using [subst_normal,subst_identityCells,subst_rightMap,subst_cell]
  exact (right_at _ _ _ _ _ _ u hi hj).eqTrans (entry h hi hj)

theorem normal_star (A N : PTm n) : Γ ⊢[PRAAx] normal (adjoint A N N) N := by
  ipra_enter [hi,hj] using [subst_recode,subst_adjoint,subst_cell]
  ipra_rw [adjoint_at _ _ _ _ _ hj hi] using [subst_recode]
  exact recode_eq _ (point_canonical _)

theorem unchanged (u : Γ ⊢[PRAAx] identityCells I N) (h : Γ ⊢[PRAAx] normal A N) :
    Γ ⊢[PRAAx] same (pull A I N) A N N := by
  have d := double h
  have a := right u (normal_star A N)
  exact chain (pre _ _ (chain (right u h) (flip d)))
    (chain (flip (reverse_product (adjoint A N N) I N N N)) (chain (star a) d))

theorem square (u : Γ ⊢[PRAAx] identityCells I N) :
    Γ ⊢[PRAAx] identityCells (rightMap I I N N N) N := by
  ipra_enter [hi,hj] with [u] using [subst_identityCells,subst_rightMap,subst_recode,subst_delta,subst_cell]
  exact (recode_congr ((right_at _ _ _ _ _ _ u hi hj).eqTrans (identity_at _ _ _ _ u hi hj))).eqTrans
    (recode_eq _ (delta_canonical _ _))

theorem integral_entry {q : PTm n} (e : Γ ⊢[PRAAx] recode q ≐ delta i j) :
    Γ ⊢[PRAAx] SpreadNeighborIntegral.integer q := by
  refine .orE (Foundations.BoundedReflection.eqb_cases i j) ?_ ?_
  · exact SpreadNeighborNumerator.integer_of_signed (e.wk.eqTrans
      ((RationalArithmetic.select_zero _ _ _ Prf.hyp0).eqTrans signed_zero.eqSymm))
  · exact SpreadNeighborNumerator.integer_of_signed (e.wk.eqTrans
      ((RationalArithmetic.select_one _ _ _ Prf.hyp0).eqTrans signed_one.eqSymm))

theorem integral_unit (u : Γ ⊢[PRAAx] identityCells I N) :
    Γ ⊢[PRAAx] integral I N := by
  ipra_enter [hi,hj] with [u] using [subst_identityCells,subst_integer,subst_cell]
  exact integral_entry (identity_at _ _ _ _ u hi hj)

theorem self (u : Γ ⊢[PRAAx] identityCells I N) (h : Γ ⊢[PRAAx] regular T M N t) :
    Γ ⊢[PRAAx] isometry T M N t t I I := by
  have a := integral_unit u
  have b := square u
  refine .andI a (.andI a (.andI (.andI b b) ?_))
  ipra_enter [hk] with [u] using [subst_identityCells,subst_same,subst_pull]
  exact unchanged u (h.allOpen.wk.impE hk)

theorem positive {F : Frames} {P : Parameters} {dim : PTm 1} {L C x : PTm n}
    (a : Γ ⊢[PRAAx] parameters P dim M N C x) (hm : Γ ⊢[PRAAx] lt zero M)
    (g : Γ ⊢[PRAAx] metric F T L N C t x) (h : Γ ⊢[PRAAx] regular T M N (pairT t x)) :
    Γ ⊢[PRAAx] le one (inst2 (order P T dim) t x) := by
  have b := self g.andE₂.andE₂.andE₁ h
  have c := (SpreadNeighborIsometryList.coverage hm g g b).andE₁
  exact le_trans (Common.one_le_succ _) (lt_congr (.eqRefl _) (order_at T t a).eqSymm c)

#print axioms unchanged
#print axioms positive

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborIdentity
