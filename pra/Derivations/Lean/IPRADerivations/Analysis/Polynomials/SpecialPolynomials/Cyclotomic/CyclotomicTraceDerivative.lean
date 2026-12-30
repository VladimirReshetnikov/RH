import IPRADerivations.Analysis.Polynomials.CompanionMatrices.GaussianMonicTraceRestart
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.TerminalVacuumCyclotomicOriginalCoordinate

/-! # The cyclotomic trace numerator as a leading coefficient

For every index k below φ(P), first multiply G by X^(P−1−k)
in the cyclotomic quotient. The leading coefficient after a
further multiplication by X Φ′ is the original trace numerator.
In reversed order the powers run from P−φ(P) through P−1. -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.CyclotomicTraceDerivative

open_ipra


open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi phi_le_self)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianMonicTrace (leading derivativeProduct orbit_trace)
open GaussianPolynomialMonicCompanion (rowShape)
open GaussianPolynomialMultiplicationMatrix (slot slot_range slot_complement)
open CyclotomicProgramTable (cyclotomicRow cyclotomic_row_length cyclotomic_row_shape)
open TerminalVacuumCyclotomicEmbeddingTrace (coefficients degree)
open TerminalVacuumCyclotomicEvaluation (coeffBody)
open TerminalVacuumCyclotomicMultiplicationTrace (matrixTrace)
open TerminalVacuumCyclotomicOrbit (rows subst_rows)
open TerminalVacuumZetaCoordinate (numerator)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def moment (G P k : PTm n) :=
  numerator coeffBody P k (phi P) (pairT (coefficients G P) (degree P))

def top (G P s : PTm n) :=
  leading (derivativeProduct (cyclotomicRow P) (rows G P s) (phi P)) (phi P)

def shiftedTrace (G P j : PTm n) := matrixTrace (rows G P j) P

ipra_subst top
ipra_subst shiftedTrace [matrixTrace,GaussianRationalMatrixTrace.subst_trace,
  TerminalVacuumCyclotomicMatrixResidual.subst_multiplication,subst_rows,phi,subst_ap2]

theorem basis (P : PTm n) (hp : Γ ⊢[PRAAx] le one P) :
    Γ ⊢[PRAAx] le one (phi P) ⋏ length (cyclotomicRow P) ≐ phi P ⋏
      rowShape (cyclotomicRow P) (phi P) zero := by
  have e := CyclotomicExactDegree.cyclotomic_degree_phi P hp
  have h := cyclotomic_row_shape (Γ := Γ) P
  have hf : Γ ⊢[PRAAx] rowShape (cyclotomicRow P) (phi P) zero := by
    ipra_eqSubst (rowShape (Syn.shift (cyclotomicRow P)) (var 0) zero : Fm PTm (n+1)) using e,h
  have hm := Common.one_le_of_pos (LeanProofs.IPRA.AnalyticNumberTheory.Order.phi_pos (Common.pos_of_one_le hp))
  exact .andI hm (.andI ((cyclotomic_row_length P).eqTrans e) hf)

theorem trace_at (G P s : PTm n) (hp : Γ ⊢[PRAAx] le one P)
    (hG : Γ ⊢[PRAAx] rowShape G (phi P) zero) :
    Γ ⊢[PRAAx] shiftedTrace G P (succ s) ≐ top G P s := by
  have h := basis P hp
  exact orbit_trace _ _ _ _ h.andE₁ h.andE₂.andE₁ h.andE₂.andE₂ hG

theorem moment_at (b G k : PTm n)
    (hG : Γ ⊢[PRAAx] rowShape G (phi (succ b)) zero)
    (hk : Γ ⊢[PRAAx] lt k (phi (succ b))) :
    Γ ⊢[PRAAx] moment G (succ b) k ≐ top G (succ b) (slot (succ b) k) := by
  have small := le_trans hk (phi_le_self _)
  refine (TerminalVacuumCyclotomicOriginalCoordinate.numerator_eq b G k hG (le_of_lt small)).eqSymm.eqTrans ?_
  change Γ ⊢[PRAAx] shiftedTrace G (succ b) (monus (succ b) k) ≐ _
  ipra_rw [Common.monus_succ_of_lt small] using [subst_shiftedTrace]
  exact trace_at _ _ _ (Common.one_le_succ b) hG

theorem reversed_slot (P m i : PTm n) (hm : Γ ⊢[PRAAx] le m P) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] slot P (slot m i) ≐ monus P m+i := by
  have a := eq_add_of_le hm
  have c := eq_add_of_le (slot_range m i hi)
  have e := c.eqTrans (congrAdd (.eqRefl _) (slot_complement m i hi))
  exact Common.monus_of_eq (a.eqTrans ((congrAdd e (.eqRefl _)).eqTrans (by ipra_ring)))

theorem reversed_moment (b G i : PTm n)
    (hG : Γ ⊢[PRAAx] rowShape G (phi (succ b)) zero)
    (hi : Γ ⊢[PRAAx] lt i (phi (succ b))) :
    let P := succ b
    Γ ⊢[PRAAx] moment G P (slot (phi P) i) ≐ top G P (monus P (phi P)+i) := by
  intro P
  refine (moment_at b G _ hG (slot_range _ _ hi)).eqTrans ?_
  ipra_rw [reversed_slot P _ i (phi_le_self P) hi] using [subst_top]

theorem reversed_moment_closed :
    let P : PTm 3 := succ (var 0)
    let G : PTm 3 := var 1
    let i : PTm 3 := var 2
    ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 3
      (rowShape G (phi P) zero ⋏ lt i (phi P) ⟶
        moment G P (slot (phi P) i) ≐ top G P (monus P (phi P)+i)) :=
  closeUniv 3 (.impI (reversed_moment _ _ _ Prf.hyp0.andE₁ Prf.hyp0.andE₂))

#print axioms basis
#print axioms trace_at
#print axioms moment_at
#print axioms reversed_slot
#print axioms reversed_moment
#print axioms reversed_moment_closed

end LeanProofs.IPRA.Analysis.CyclotomicTraceDerivative
