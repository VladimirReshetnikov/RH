import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadMatrixCompression
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborPullAdjoint

/-! The Frobenius pairing tr(A* B) is unchanged when both tables are
multiplied on the left by U with U* U = 1, or on the right by V with
V V* = 1. Taking adjoints reverses it. Hence the energy of a table is
that of its adjoint and of its image under such maps, and a form
keeps its energy under a change of coordinates X with X X* = 1.
Identity tables are compared after recoding, so the hypotheses can be
moved along bounded matrix equalities. -/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadIsometryPairing

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (delta subst_delta)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalSyntheticCoefficientValues (qmul_recode_left qmul_recode_right)
open GaussianTranslatedNonconstant (recode subst_recode recode_congr)
open GaussianRationalMatrixFiniteSums (scalar_body_at subst_scalarData)
open GaussianRationalRightMapRank (rightMap right_map_cell subst_rightMap)
open GaussianRationalRightInverseRank (identityCells identityRow subst_identityRow
  subst_identityCells)
open GaussianRationalRightMapComposition (left_inverse_map_at)
open SpreadOrthogonalProjector (adjoint subst_adjoint)
open SpreadMatrixTrace (tr same subst_same chain pre post flip trace_eq assoc star
  reverse_product cyclic read)
open SpreadProjectionPairing (pairing)
open SpreadMatrixCompression (energy)
open SpreadNeighborTraceForm (pull)
open SpreadNeighborPullAdjoint (double_adjoint_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem pairing_congr {A A' B B' M N : PTm n} (ha : Γ ⊢[PRAAx] same A A' M N)
    (hb : Γ ⊢[PRAAx] same B B' M N) :
    Γ ⊢[PRAAx] pairing A B M N ≐ pairing A' B' M N :=
  trace_eq (chain (post B N (star ha)) (pre (adjoint A' M N) N hb))

theorem identity_at {T N i j : PTm n} (h : Γ ⊢[PRAAx] identityCells T N)
    (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] recode (cell T i j) ≐ delta i j := by
  have r : Γ ⊢[PRAAx] identityRow T N i := by
    ipra_elim h at i with [hi] using [identityCells,subst_identityRow]
  ipra_elim r at j with [hj] using [identityRow,subst_recode,subst_cell,subst_delta]

theorem identity_of_same {T S N : PTm n} (e : Γ ⊢[PRAAx] same T S N N)
    (h : Γ ⊢[PRAAx] identityCells S N) : Γ ⊢[PRAAx] identityCells T N := by
  unfold identityCells
  ipra_enter [hi] with [e,h] using [subst_same,subst_identityCells,subst_identityRow]
  unfold identityRow
  ipra_enter [hj] with [hi,e,h] using [subst_same,subst_identityCells]
  exact (recode_congr (read e hi hj)).eqTrans (identity_at h hi hj)

theorem absorb_left (X B M N K : PTm n) :
    Γ ⊢[PRAAx] same (rightMap (adjoint (adjoint X M N) N M) B M N K) (rightMap X B M N K) M K := by
  unfold same
  ipra_enter [hi] using [subst_rightMap,subst_adjoint]
  unfold SpreadMatrixTrace.row
  ipra_enter [hj] with [hi] using [subst_rightMap,subst_adjoint]
  refine (right_map_cell _ _ _ _ _ _ _ hi hj).eqTrans (Prf.eqTrans ?_
    (right_map_cell _ _ _ _ _ _ _ hi hj).eqSymm)
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hk] with [hi] using [subst_rightMap,subst_adjoint,subst_scalarData]
  refine (scalar_body_at _ _ _ _ _).eqTrans (Prf.eqTrans ?_ (scalar_body_at _ _ _ _ _).eqSymm)
  exact (qmul_congr (double_adjoint_at _ _ _ _ _ hi hk) (.eqRefl _)).eqTrans
    (qmul_recode_left _ _)

theorem restored {Q F K M : PTm n} (h : Γ ⊢[PRAAx] identityCells (rightMap Q F M K M) M)
    (T X L N : PTm n) :
    Γ ⊢[PRAAx] same (rightMap T (rightMap Q (rightMap F X K M N) M K N) L M N)
      (rightMap T X L M N) L N := by
  unfold same
  ipra_enter [hi] with [h] using [subst_rightMap,subst_identityCells]
  unfold SpreadMatrixTrace.row
  ipra_enter [hj] with [hi,h] using [subst_rightMap,subst_identityCells]
  refine (right_map_cell _ _ _ _ _ _ _ hi hj).eqTrans (Prf.eqTrans ?_
    (right_map_cell _ _ _ _ _ _ _ hi hj).eqSymm)
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hk] with [hj,h] using [subst_rightMap,subst_identityCells,subst_scalarData]
  refine (scalar_body_at _ _ _ _ _).eqTrans (Prf.eqTrans ?_ (scalar_body_at _ _ _ _ _).eqSymm)
  exact (qmul_congr (.eqRefl _) (left_inverse_map_at _ _ _ _ _ _ _ _ h hk hj)).eqTrans
    (qmul_recode_right _ _)

theorem pairing_isometry (U A B K M N : PTm n)
    (h : Γ ⊢[PRAAx] identityCells (rightMap (adjoint U K M) U M K M) M) :
    Γ ⊢[PRAAx] pairing (rightMap U A K M N) (rightMap U B K M N) K N ≐ pairing A B M N := by
  let D := rightMap U B K M N
  have e := chain (post D N (reverse_product (Γ := Γ) U A K M N))
    (assoc (adjoint A M N) (adjoint U K M) D N M K N)
  exact trace_eq (chain e (restored h (adjoint A M N) B N N))

theorem pairing_adjoint (A B M N : PTm n) :
    Γ ⊢[PRAAx] pairing (adjoint A M N) (adjoint B M N) N M ≐ pairing B A M N :=
  (trace_eq (absorb_left A (adjoint B M N) M N M)).eqTrans (cyclic A (adjoint B M N) M N)

theorem pairing_coisometry (V A B M N L : PTm n)
    (h : Γ ⊢[PRAAx] identityCells (rightMap V (adjoint V N L) N L N) N) :
    Γ ⊢[PRAAx] pairing (rightMap A V M N L) (rightMap B V M N L) M L ≐ pairing A B M N := by
  let W := adjoint V N L
  have h' : Γ ⊢[PRAAx] identityCells (rightMap (adjoint W L N) W N L N) N :=
    identity_of_same (absorb_left V W N L N) h
  exact (pairing_adjoint (rightMap B V M N L) (rightMap A V M N L) M L).eqSymm.eqTrans
    ((pairing_congr (reverse_product B V M N L) (reverse_product A V M N L)).eqTrans
      ((pairing_isometry W (adjoint B M N) (adjoint A M N) L N M h').eqTrans
        (pairing_adjoint B A M N)))

theorem energy_isometry (U A K M N : PTm n)
    (h : Γ ⊢[PRAAx] identityCells (rightMap (adjoint U K M) U M K M) M) :
    Γ ⊢[PRAAx] energy (rightMap U A K M N) K N ≐ energy A M N :=
  pairing_isometry U A A K M N h

theorem energy_coisometry (V A M N L : PTm n)
    (h : Γ ⊢[PRAAx] identityCells (rightMap V (adjoint V N L) N L N) N) :
    Γ ⊢[PRAAx] energy (rightMap A V M N L) M L ≐ energy A M N :=
  pairing_coisometry V A A M N L h

theorem energy_adjoint (A M N : PTm n) :
    Γ ⊢[PRAAx] energy (adjoint A M N) N M ≐ energy A M N :=
  pairing_adjoint A A M N

theorem energy_pull (T X N : PTm n)
    (h : Γ ⊢[PRAAx] identityCells (rightMap X (adjoint X N N) N N N) N) :
    Γ ⊢[PRAAx] energy (pull T X N) N N ≐ energy T N N := by
  let W := adjoint X N N
  have h' : Γ ⊢[PRAAx] identityCells (rightMap (adjoint W N N) W N N N) N :=
    identity_of_same (absorb_left X W N N N) h
  exact (energy_isometry W (rightMap T X N N N) N N N h').eqTrans (energy_coisometry X T N N N h)

#print axioms pairing_isometry
#print axioms pairing_coisometry
#print axioms energy_pull

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadIsometryPairing
