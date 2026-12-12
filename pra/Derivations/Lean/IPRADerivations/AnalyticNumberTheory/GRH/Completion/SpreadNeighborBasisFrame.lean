import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborBasisInverse

/-! Transport a pair of rectangular frames through a certified
change of basis. Multiply the primal columns by the expanded basis
and the dual columns by the adjoint of its computed inverse. Their
pairing stays the identity and the Gram matrix acquires the square
of the same expansion factor. -/

set_option autoImplicit false
set_option maxHeartbeats 155000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborBasisVolume

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalRightMapRank (rightMap)
open GaussianRationalRightInverseRank (identityCells)
open GaussianPolynomialDeterminantTerms (subst_cell)
open GaussianRationalHorner (subst_qmul)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianReciprocalHorner (qmul_associative)
open SourceCoefficientReductionSignedScalar (signed subst_signed)
open SpreadNeighborTraceForm (pull subst_pull)
open SpreadNeighborDiscriminantMatrix (scale scales adjoint_scales subst_scale)
open SpreadNeighborTraceScale (times after entry scaled subst_scaled)
open SpreadNeighborDeterminantScaling (natural_mul)
open SpreadInducedAction (identity_of_same)
open SpreadMatrixTrace (same subst_same read assoc reverse_product pre post flip)
open SpreadNeighborIdentity (normal double right)
open SpreadOrthogonalProjector (adjoint gram)
open SpreadNeighborGramFrame (transported diagonal frame)

variable {n : ℕ} {Γ : List (Fm PTm n)} {e p X Y N H U L T C : PTm n}

theorem dual (h : Γ ⊢[PRAAx] identityCells (rightMap (adjoint U L N) H N L N) N)
    (hy : Γ ⊢[PRAAx] normal Y N) (g : Γ ⊢[PRAAx] identityCells (rightMap Y X N N N) N) :
    Γ ⊢[PRAAx] identityCells (rightMap (adjoint (rightMap U (adjoint Y N N) L N N) L N)
      (rightMap H X L N N) N L N) N := by
  let V := adjoint U L N
  have e := SpreadMatrixTrace.chain (reverse_product U (adjoint Y N N) L N N)
    (post V L (double hy))
  have a := SpreadMatrixTrace.chain (assoc Y V H N N L N) (right h hy)
  exact identity_of_same (SpreadMatrixTrace.chain (post (rightMap H X L N N) N e)
    (SpreadMatrixTrace.chain (flip (assoc (rightMap Y V N N L) H X N L N N)) (post X N a))) g

theorem squared (T X p N : PTm n) :
    Γ ⊢[PRAAx] scaled (pull T (scale (signed p zero) X N) N)
      (pull T X N) (signed (p*p) zero) N := by
  have a := after (adjoint X N N) (after T (scales (Γ := Γ) (signed p zero) X N))
  have b := times (rightMap T (scale (signed p zero) X N) N N N)
    (adjoint_scales (Γ := Γ) p zero X N)
  ipra_enter [hi,hj] with [a,b] using [subst_scaled,subst_signed,subst_pull,subst_scale,subst_cell,
    subst_qmul,GaussianRationalRightMapRank.subst_rightMap,SpreadOrthogonalProjector.subst_adjoint]
  exact (entry b hi hj).eqTrans ((qmul_congr (.eqRefl _) (entry a hi hj)).eqTrans
    ((qmul_associative _ _ _).eqSymm.eqTrans (qmul_congr (natural_mul _ _) (.eqRefl _))))

theorem primal {S : PTm n} (h : Γ ⊢[PRAAx] same T (gram H L N) N N)
    (v : Γ ⊢[PRAAx] scaled S (pull T X N) (signed (p*p) zero) N) :
    Γ ⊢[PRAAx] same S (gram (rightMap H (scale (signed p zero) X N) L N N) L N) N N := by
  let B := scale (signed p zero) X N
  refine SpreadMatrixTrace.chain ?_ (flip (transported H B L N))
  refine SpreadMatrixTrace.chain ?_ (pre (adjoint B N N) N (post B N h))
  have a := squared (Γ := Γ) T X p N
  unfold B
  ipra_enter [hi,hj] with [v,a] using [subst_scaled,subst_signed,subst_pull,subst_scale,subst_cell]
  exact (entry v hi hj).eqTrans (entry a hi hj).eqSymm

theorem transport {S : PTm n} (u : Γ ⊢[PRAAx] chain e N) (hp : Γ ⊢[PRAAx] le one p)
    (h : Γ ⊢[PRAAx] same T (gram H L N) N N)
    (f : Γ ⊢[PRAAx] identityCells (rightMap (adjoint U L N) H N L N) N)
    (v : Γ ⊢[PRAAx] scaled S (pull T (matrix e) N) (signed (p*p) zero) N)
    (d : Γ ⊢[PRAAx] diagonal (gram (rightMap U (adjoint (inverse e p N) N N) L N N) L N) N C) :
    Γ ⊢[PRAAx] frame S (rightMap H (expanded e p N) L N N)
      (rightMap U (adjoint (inverse e p N) N N) L N N) L N C := by
  have a := computed u hp
  exact .andI (primal h v) (.andI (dual f a.andE₁ a.andE₂) d)

#print axioms transport

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborBasisVolume
