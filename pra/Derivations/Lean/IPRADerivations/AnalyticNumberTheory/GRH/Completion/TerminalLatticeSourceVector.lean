import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeCyclicShort
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticePolynomialTransport

/-! A charged action commutes with the source companion. The
companion has a cyclic first vector, so a monic relation for
the charged action on that one vector holds on every column.
The charged action itself need not have a cyclic vector. -/

set_option autoImplicit false
set_option maxHeartbeats 410000
set_option maxRecDepth 7100

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeCyclic

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open Primes (prime)
open RationalGaussianEmbedding (scalarOne)
open SpreadMatrixTrace (same chain flip subst_same)
open SpreadCodedMatrixAlgebra (matId rightMap_id_left rightMap_canonical canonicalCells)
open TerminalIndexedMatrix (lift)
open TerminalCrossScalar (rows subst_rows)
open TerminalLatticeKrylov (col transition orbit reversed orbit_succ subst_col subst_transition
  subst_reversed subst_orbit)
open TerminalLatticePolynomial (central change_polynomial change_power polynomial_canonical
  power_canonical polynomial_on power_on annihilator)
open TerminalLatticeBlocks (satisfiesMonic generator_monic)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def vectorEquation (C U m : PTm n) :=
  let b := basis m zero
  same (rightMap (reversed U b m m) (col (transition (rows C m) m) m zero) m m one)
    (orbit U b m m) m one

ipra_subst vectorEquation

private theorem positive_orbit (U b m j : PTm n) (hj : Γ ⊢[PRAAx] le one j) :
    Γ ⊢[PRAAx] canonicalCells (orbit U b m j) m one := by
  ipra_rw [Common.pos_of_one_le hj,orbit_succ]
  exact rightMap_canonical _ _ _ _ _

theorem from_vector (P C U m : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (comm : Γ ⊢[PRAAx] central (op P m) U m)
    (e : Γ ⊢[PRAAx] vectorEquation C U m) :
    Γ ⊢[PRAAx] annihilator (rows C m) U m m := by
  let B := col (transition (rows C m) m) m zero
  refine determined P _ _ m (change_polynomial (op P m) U U B m m m comm)
    (change_power (op P m) U U m m m comm) (polynomial_canonical _ _ _ _) (power_canonical _ _ _) ?_
  have t := chain (power_on U (basis m zero) m m)
    (rightMap_id_left _ _ _ (positive_orbit _ _ _ _ hm))
  exact chain (polynomial_on _ _ _ _ _) (chain e (flip t))

theorem vector_monic (p P C A m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hm : Γ ⊢[PRAAx] le one m)
    (comm : Γ ⊢[PRAAx] central (op P m) (lift A m) m)
    (coeff : Γ ⊢[PRAAx] TerminalWeightedLocal.coefficients p scalarOne C m)
    (e : Γ ⊢[PRAAx] vectorEquation C (lift A m) m) :
    Γ ⊢[PRAAx] satisfiesMonic p A m :=
  generator_monic _ _ _ _ hp hm (from_vector _ _ _ _ hm comm e) coeff

#print axioms from_vector
#print axioms vector_monic

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeCyclic
