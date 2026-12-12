import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborSourceChart

/-! Produce the literal inverse-row lifts for the finite atlas.
Take Q integral with Q* S + D E = I. Then R = X Q is integral
and R* T = D (Q* S) G. Adding back D E (D G) does not change
any of the residues of this matrix modulo D. -/

set_option autoImplicit false
set_option maxHeartbeats 210000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSourceLift

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalHorner (qadd subst_qmul)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalSyntheticCoefficientValues (qmul_recode_left)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianTranslatedNonconstant (recode recode_eq)
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open GaussianRationalRightInverseRank (identityCells subst_identityCells)
open SourceCoefficientReductionSignedScalar (signed signed_canonical subst_signed)
open SpreadOrthogonalProjector (adjoint subst_adjoint)
open SpreadMatrixTrace (same subst_same chain flip assoc pre post reverse_product read)
open SpreadNeighborTraceForm (pull subst_pull)
open SpreadNeighborTraceScale (scaled subst_scaled)
open SpreadNeighborIntegral (integral subst_integral integer)
open SpreadNeighborIntegralBasis (Basis shape subst_shape subst_data)
open SpreadNeighborTraceProducts (agrees subst_agrees column_trace)
open SpreadNeighborPartMatrix (tests)
open SpreadNeighborClearing (clear subst_clear subst_check)
open SpreadNeighborIntegralResidue (holds subst_holds multiply add)
open SpreadNeighborScalar (residue)
open SpreadNeighborBezout (unit subst_unit reconstruct distribute)
open SpreadNeighborSourceCancellation (numerator subst_numerator cleared)
open SpreadNeighborSourceAdjoint (adjoint_product)
open SpreadNeighborIntegralProduct (matrix)
open SpreadNeighborResidueMatrix (entry)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {B : Basis} {N S T U E D X G Q i f y : PTm n}

theorem multiple {a : PTm n} (hd : Γ ⊢[PRAAx] le one D) (h : Γ ⊢[PRAAx] integer a) :
    Γ ⊢[PRAAx] holds (clear a D) D zero := by
  have v : Γ ⊢[PRAAx] holds (signed D zero) D D :=
    .andI (SpreadNeighborNumerator.integer_of_signed (recode_eq _ (signed_canonical _ _)))
      (congrAp2 remF (SpreadNeighborLiftMatrix.nat_residue D D) (.eqRefl D))
  have e := multiply (r := residue a D) hd (.andI h (.eqRefl _)) v
  refine .andI e.andE₁ (e.andE₂.eqTrans ?_)
  refine (congrAp2 remF ?_ (.eqRefl _)).eqTrans
    (rem_add_mul' (q := residue a D) (Common.pos_of_one_le hd))
  ipra_ring

theorem unchanged {a b c r : PTm n} (hd : Γ ⊢[PRAAx] le one D)
    (e : Γ ⊢[PRAAx] qadd a b ≐ recode c) (h : Γ ⊢[PRAAx] holds (clear a D) D r)
    (g : Γ ⊢[PRAAx] integer b) :
    Γ ⊢[PRAAx] holds (clear c D) D r := by
  have v : Γ ⊢[PRAAx] qadd (clear a D) (clear b D) ≐ clear c D :=
    (distribute _ _ _).eqTrans ((qmul_congr e (.eqRefl _)).eqTrans (qmul_recode_left _ _))
  ipra_rw [v.eqSymm] using [subst_holds]
  have q := add hd h (multiple hd g)
  exact .andI q.andE₁ (q.andE₂.eqTrans (congrAp2 remF (add_zero _) (.eqRefl _)))

theorem lifted_adjoint (Q : PTm n) (a : Γ ⊢[PRAAx] identityCells (rightMap X G N N N) N)
    (h : Γ ⊢[PRAAx] same (pull T X N) U N N) :
    let R := rightMap X Q N N N
    let V := adjoint Q N N
    Γ ⊢[PRAAx] same (rightMap (adjoint R N N) T N N N)
      (rightMap (rightMap V U N N N) G N N N) N N := by
  intro R V
  exact chain (post T N (reverse_product X Q N N N))
    (chain (assoc V (adjoint X N N) T N N N N)
      (chain (pre V N (adjoint_product a h)) (flip (assoc V U G N N N N))))

theorem lifted_tests (hd : Γ ⊢[PRAAx] le one D)
    (hb : Γ ⊢[PRAAx] shape B N D y)
    (v : Γ ⊢[PRAAx] agrees B T N D i f y)
    (hx : Γ ⊢[PRAAx] integral X N)
    (a : Γ ⊢[PRAAx] identityCells (rightMap X G N N N) N)
    (h : Γ ⊢[PRAAx] same (pull T X N) U N N)
    (g : Γ ⊢[PRAAx] scaled U S (signed D zero) N)
    (q : Γ ⊢[PRAAx] integral Q N) (e : Γ ⊢[PRAAx] integral E N)
    (b : Γ ⊢[PRAAx] unit (rightMap (adjoint Q N N) S N N N) E D N)
    (d : Γ ⊢[PRAAx] SpreadNeighborRowTests.scaled G N D) :
    Γ ⊢[PRAAx] tests B D i f N y G (rightMap X Q N N N) := by
  have r := matrix hx q
  have u := cleared d
  have l := lifted_adjoint Q a h
  have m := SpreadNeighborTraceScale.times G (SpreadNeighborTraceScale.after (adjoint Q N N) g)
  have w := matrix e u.andE₁
  have c := u.andE₂
  ipra_enter [ht,hj] with [hd,hb,v,r,l,m,w,c,b] using [subst_shape,subst_agrees,subst_integral,
    subst_adjoint,subst_rightMap,subst_same,subst_scaled,subst_signed,subst_unit,subst_numerator,
    subst_check,subst_cell,subst_data,SpreadNeighborIntegral.subst_column]
  refine unchanged hd (reconstruct b c ht hj) ?_ (entry w ht hj)
  have eq := (read l ht hj).eqTrans
    ((SpreadNeighborTraceScale.entry m ht hj).eqTrans (qmul_commutative _ _))
  unfold clear
  ipra_rw [eq.eqSymm] using [subst_holds]
  exact column_trace hd hb v r ht hj

#print axioms lifted_tests

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSourceLift
