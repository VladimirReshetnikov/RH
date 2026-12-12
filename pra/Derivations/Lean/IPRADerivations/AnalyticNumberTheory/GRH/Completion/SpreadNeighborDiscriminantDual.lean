import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborDiscriminantMatrix

/-! A single cleared trace dual works at every good prime.
Suppose the integral matrix A satisfies A* S = Δ I. Then
Q = a A and E = −b I satisfy Q* S + D E = I, where a and b
are computed from Δ and D. No inverse of S is computed modulo D. -/

set_option autoImplicit false
set_option maxHeartbeats 160000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborDiscriminantDual

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalFiberVandermonde (delta delta_canonical subst_delta)
open GaussianRationalHorner (qmul subst_qadd subst_qmul)
open GaussianRationalSyntheticDivision (qmul_congr qadd_congr)
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open SourceCoefficientReductionSignedScalar (signed subst_signed)
open SpreadOrthogonalProjector (adjoint subst_adjoint)
open SpreadMatrixTrace (same subst_same read)
open SpreadNeighborBezout (unit)
open SpreadNeighborIntegral (integral subst_integral)
open SpreadNeighborDiscriminantMatrix (scale subst_scale diagonal subst_diagonal diagonal_at
  adjoint_scales integral_scaled integral_diagonal scales)
open SpreadNeighborDiscriminantScalar (factor correction subst_factor subst_correction combine
  integer_signed)
open SpreadNeighborTraceScale (times entry)
open SpreadNeighborNormalize (unit_pivot two_square)
open SpreadNeighborIdeal (subst_gcd)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {A S N Δ D p i j : PTm n}

def coprime (Δ D : PTm n) := gcd Δ D ≐ one

theorem subst_coprime {m : ℕ} (σ : Fin n → PTm m) (Δ D : PTm n) :
    (coprime Δ D).subst σ = coprime (Syn.subst σ Δ) (Syn.subst σ D) := by
  change (Syn.subst σ (gcd Δ D) ≐ Syn.subst σ one) = _
  rw [SpreadNeighborIdeal.subst_gcd]
  simp only [coprime,one,PTm.subst_succ,PTm.subst_zero]

def dual (A S Δ N : PTm n) :=
  integral A N ⋏ same (rightMap (adjoint A N N) S N N N) (diagonal (signed Δ zero) N) N N

def left (A Δ D N : PTm n) := scale (factor Δ D) A N

def error (Δ D N : PTm n) := diagonal (correction Δ D) N

ipra_subst dual [subst_integral,subst_same,subst_rightMap,subst_adjoint,subst_diagonal,subst_signed]
ipra_subst left [subst_scale,subst_factor]
ipra_subst error [subst_diagonal,subst_correction]

theorem product_at (D : PTm n) (h : Γ ⊢[PRAAx] dual A S Δ N)
    (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] cell (rightMap (adjoint (left A Δ D N) N N) S N N N) i j ≐
      qmul (factor Δ D) (qmul (signed Δ zero) (delta i j)) := by
  have e := (read h.andE₂ hi hj).eqTrans (diagonal_at _ hi hj)
  exact (entry (times S (adjoint_scales (SpreadNeighborNormalize.inverse Δ D) zero A N)) hi hj).eqTrans
    (qmul_congr (.eqRefl _) e)

theorem certificate (hd : Γ ⊢[PRAAx] le two D) (hc : Γ ⊢[PRAAx] gcd Δ D ≐ one)
    (h : Γ ⊢[PRAAx] dual A S Δ N) :
    let Q := left A Δ D N
    let E := error Δ D N
    Γ ⊢[PRAAx] integral Q N ⋏ integral E N ⋏
      unit (rightMap (adjoint Q N N) S N N N) E D N := by
  intro Q E
  refine .andI (integral_scaled (scales _ _ _) (integer_signed _ _) h.andE₁)
    (.andI (integral_diagonal N (integer_signed _ _)) ?_)
  change Γ ⊢[PRAAx] coprime Δ D at hc
  unfold Q E
  ipra_enter [hi,hj] with [hd,hc,h] using [subst_dual,subst_coprime,subst_cell,subst_left,
    subst_error,subst_adjoint,subst_rightMap,subst_qadd,subst_qmul,subst_signed,subst_delta]
  exact (qadd_congr (product_at _ h hi hj) (qmul_congr (.eqRefl _) (diagonal_at _ hi hj))).eqTrans
    (combine hd hc (delta_canonical _ _))

theorem at_prime (hp : Γ ⊢[PRAAx] Primes.prime p)
    (good : Γ ⊢[PRAAx] neg (rem Δ p ≐ zero)) (h : Γ ⊢[PRAAx] dual A S Δ N) :
    let Q := left A Δ (p*p) N
    let E := error Δ (p*p) N
    Γ ⊢[PRAAx] integral Q N ⋏ integral E N ⋏
      unit (rightMap (adjoint Q N N) S N N N) E (p*p) N :=
  certificate (two_square hp.andE₁) (unit_pivot hp good).andE₂ h

#print axioms at_prime

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborDiscriminantDual
