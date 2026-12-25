import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPowerRowResidue
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicBaseLastColumn
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.PowerReductionIntegral
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.PrimitivePowerReading

/-! # Evaluating the last cyclotomic power column at a primitive root

The only trace input is the reconstruction of column φ(P) by the
first φ(P) columns. The reduction matrix supplies the integer readings. -/

set_option autoImplicit false
set_option maxHeartbeats 165000
set_option maxRecDepth 20000

namespace LeanProofs.IPRA.Analysis.CyclotomicPowerColumn

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory
open GRH.SpreadNeighborTraceReduction (reduction subst_reduction matrix_integer)
open GRH.SpreadNeighborIntegralResidue (subst_holds)
open ModularArithmetic (primitivePeriod)
open Totient (phi phi_le_self)
open TotientCorollaries (phi_lt)
open GaussianResidueDot (matrixResidueColumn holds_matrix_residue_column readsColumn)
open RationalLocalInversion (scaleMat)
open RationalMatrixAlgebra (matMul identityMat)
open RationalMatrixValuation (modAt)
open RationalMetricGraph (evaluationRow evaluation_modAt)
open RationalRowSpanGaussianEmbedding (matrix matrix_lookup subst_matrix)
open RationalSignedInteger (natCode)

variable {n : ℕ} {Γ : List (Fm PTm n)} {P p W : PTm n}

theorem lastPower_read (p : PTm n) (hd : Γ ⊢[PRAAx] lt one (phi P)) :
    Γ ⊢[PRAAx] readsColumn matrixResidueColumn p (phi P)
      (matrix (lastPower P) (phi P) one) zero (pairT p (pairT (reduction P) (phi P))) := by
  unfold readsColumn
  ipra_enter [hi] with [hd] using [subst_matrix,subst_lastPower,subst_pairT,subst_reduction,phi]
  have large := le_trans hd (phi_le_self _)
  ipra_rw [matrix_lookup _ _ _ _ _ hi (le_refl one),lastPower_at hd hi] using [subst_holds]
  exact holds_matrix_residue_column _ _ _ _
    (matrix_integer (le_trans Common.one_le_two large) hi (phi_lt large))

theorem lastPower_modAt_of_reproduces (hp : Γ ⊢[PRAAx] Primes.prime p)
    (nd : Γ ⊢[PRAAx] neg (dvd p P)) (hd : Γ ⊢[PRAAx] lt one (phi P))
    (root : Γ ⊢[PRAAx] primitivePeriod p W P)
    (rel : Γ ⊢[PRAAx] Ramanujan.reproduces matrixResidueColumn p P (phi P) (phi P)
      (pairT p (pairT (reduction P) (phi P)))) :
    Γ ⊢[PRAAx] modAt p one (matMul (evaluationRow W (phi P)) (lastPower P) one (phi P) one)
      (scaleMat (natCode (pw W (phi P))) (identityMat one) one one) one one := by
  have large := le_trans hd (phi_le_self P)
  exact evaluation_modAt hp (lastPower_read p hd)
    (Ramanujan.primitive_power_relation hp nd (le_trans Common.one_le_two large)
      (phi_lt large) (phi_le_self P) root rel)

#print axioms lastPower_read
#print axioms lastPower_modAt_of_reproduces

end LeanProofs.IPRA.Analysis.CyclotomicPowerColumn
