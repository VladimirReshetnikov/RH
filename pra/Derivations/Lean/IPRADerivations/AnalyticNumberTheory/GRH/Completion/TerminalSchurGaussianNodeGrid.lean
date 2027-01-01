import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalSchurGaussianNode
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalSchurGaussianMatrixRows

/-! # The normalized filling action on every signed grid word

The permutation, the assignment of columns and the scalar
are fixed across the whole grid. Only the word varies. -/

set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 28000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSchurGaussianNode

open_ipra
open LeanProofs.IPRA.Analysis
open ComplexLogarithmRemainder (normSq subst_normSq)
open GaussianDominantPairAlgebra (subst_radiusPoint)
open GaussianFillingAction (coordinateCount subst_coordinateCount dimensions assignedDimensions
  subst_dimensions subst_assignedDimensions radialTop radialDen subst_radialTop subst_radialDen
  radialFactor subst_radialFactor)
open GaussianMatrixEnergy (subst_squaredGain)
open GaussianNamedPositiveExponentialOrder (subst_realOrder)
open GaussianRadialSplit (scale subst_scale)
open GaussianRationalMetric (subst_squaredTolerance)
open RationalArithmetic (subst_multiply)
open SpreadMassFibers (covers subst_covers)
open TerminalFillingProductAction (fillingValid subst_fillingValid retainedFillingCount subst_retainedFillingCount)
open TerminalSchurGaussianMatrix (tests)
open TerminalSchurGaussianSignedNodes (data subst_data step step_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}
  {D F d M y N v B E L T U w : PTm n} {g σ τ : PTm 2}

def parameters (D F d M y v B E L p w C : PTm n) :=
  pairVector 11 ![D,F,d,M,y,v,B,E,L,p,w,C]

ipra_subst parameters [pairVector]

private def matrixTerm (g perm : PTm 2) : PTm 13 :=
  matrix g perm (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) (var 8)
    (var 9) (var 10) (data (var 11) (var 0) one (var 12))

private def topTerm : PTm 13 :=
  let z := data (var 11) (var 0) one (var 12)
  radialTop (var 9) (energy (var 2) (var 4) z) (divisor (var 8) z) (var 10)

private def denTerm : PTm 13 := radialDen (var 10)

private def pack (t : PTm 13) : PTm 2 :=
  Syn.subst (Matrix.vecCons (var 0) (pairVectorField 11 (var 1))) t

private theorem pack_at (t : PTm 13) (D F d M y v B E L p w C i : PTm n) :
    Γ ⊢[PRAAx] inst2 (pack t) i (parameters D F d M y v B E L p w C) ≐
      Syn.subst ![i,D,F,d,M,y,v,B,E,L,p,w,C] t :=
  subst_pairVector_eq (k := 11) t i ![D,F,d,M,y,v,B,E,L,p,w,C]

def matrixBody (g perm : PTm 2) := pack (matrixTerm g perm)
def topBody := pack topTerm
def denBody := pack denTerm

theorem matrix_at (g σ : PTm 2) (D F d M y v B E L p w C i : PTm n) :
    Γ ⊢[PRAAx] inst2 (matrixBody g σ) i (parameters D F d M y v B E L p w C) ≐
      matrix g σ D F d M y v B E L p (data w i one C) := by
  refine (pack_at (matrixTerm g σ) D F d M y v B E L p w C i).eqTrans ?_
  simp only [matrixTerm,subst_matrix,subst_data,InductTactics.subst_one,Syn.subst_var,Matrix.cons_val]
  with_reducible exact .eqRefl _

theorem top_at (D F d M y v B E L p w C i : PTm n) :
    Γ ⊢[PRAAx] inst2 topBody i (parameters D F d M y v B E L p w C) ≐
      radialTop L (energy F M (data w i one C)) (divisor E (data w i one C)) p := by
  refine (pack_at topTerm D F d M y v B E L p w C i).eqTrans ?_
  simp only [topTerm,subst_radialTop,subst_energy,subst_divisor,subst_data,InductTactics.subst_one,Syn.subst_var,Matrix.cons_val]
  with_reducible exact .eqRefl _

theorem den_at (D F d M y v B E L p w C i : PTm n) :
    Γ ⊢[PRAAx] inst2 denBody i (parameters D F d M y v B E L p w C) ≐
      radialDen p := by
  refine (pack_at denTerm D F d M y v B E L p w C i).eqTrans ?_
  simp only [denTerm,subst_radialDen,Syn.subst_var,Matrix.cons_val]
  with_reducible exact .eqRefl _

theorem grid_tests (p C : PTm n) (hd : Γ ⊢[PRAAx] fillingValid D d)
    (hn : Γ ⊢[PRAAx] dimensions D d N) (hf : Γ ⊢[PRAAx] dimensions F M N)
    (c : Γ ⊢[PRAAx] covers g d M y) (h : Γ ⊢[PRAAx] assignedDimensions g D F d y)
    (ht : Γ ⊢[PRAAx] le one T) (hu : Γ ⊢[PRAAx] le one U) (hl : Γ ⊢[PRAAx] le one L)
    (hb : Γ ⊢[PRAAx] le one B) (he : Γ ⊢[PRAAx] le one E) (hw : Γ ⊢[PRAAx] le one w)
    (inverse : Γ ⊢[PRAAx] Permutation.invAll σ τ (coordinateCount F M) v)
    (scalar : Γ ⊢[PRAAx] le (normSq v * U) (T * (B*B))) :
    let args := parameters D F d M y v B E L p w C
    let k := retainedFillingCount D d
    Γ ⊢[PRAAx] tests (matrixBody g σ) topBody denBody (scale L) (two * coordinateCount F M)
        w C E k k (radialFactor g D d M N y T U L) args args := by
  dsimp only
  unfold tests
  ipra_enter [_hi] with [hd,hn,hf,c,h,ht,hu,hl,hb,he,hw,inverse,scalar] using
    [subst_fillingValid,subst_dimensions,subst_covers,subst_assignedDimensions,
     Permutation.subst_invAll,subst_coordinateCount,subst_normSq,
     subst_parameters,subst_scale,subst_retainedFillingCount,subst_radialFactor,InductTactics.subst_one,InductTactics.subst_two]
  ipra_scope i sh Δ shifting [D,F,d,M,y,v,B,E,L,p,w,C]
  have pos : Δ ⊢[PRAAx] le one (step (data w' i one C')) :=
    le_congr (.eqRefl _) (step_at _ _ _ _).eqSymm hw
  have bound := node_test p' hd hn hf c h ht hu hl hb he pos inverse scalar
  have rb := den_at (Γ := Δ) D' F' d' M' y' v' B' E' L' p' w' C' i
  have ra := top_at (Γ := Δ) D' F' d' M' y' v' B' E' L' p' w' C' i
  refine .andI (le_congr (.eqRefl _) rb.eqSymm bound.andE₁) (.andI ?_ ?_)
  · ipra_rw [matrix_at g σ D' F' d' M' y' v' B' E' L' p' w' C' i,ra,rb] using
      [subst_squaredGain,subst_multiply,subst_squaredTolerance]
    exact bound.andE₂.andE₁
  · ipra_rw [ra,rb] using [subst_realOrder,subst_radiusPoint]
    exact bound.andE₂.andE₂

#print axioms subst_parameters
#print axioms pack_at
#print axioms matrix_at
#print axioms top_at
#print axioms den_at
#print axioms grid_tests

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSchurGaussianNode
