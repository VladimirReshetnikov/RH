import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeBlocksInverse

/-! The lattice may be given by integral inclusions. In particular
the local matrices in the inclusions need not be normalized and the
basis matrix need not itself be integral. -/

set_option autoImplicit false
set_option maxHeartbeats 410000
set_option maxRecDepth 7100

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeBlocks

open_ipra exports
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (table table_lookup)
open GaussianRationalRightMapRank (rightMap right_map_cell subst_rightMap)
open Primes (prime)
open SpreadCodedPAdicIntegrality (matIntegral matDivisible matDivisibleRow matDivisible_at
  matIntegral_rightMap subst_matIntegral subst_matDivisible qDivisible qDivisible_congr)
open SpreadMatrixTrace (same row read chain flip pre post assoc subst_same)
open GaussianRationalHorner (qzero)
open SpreadCodedMatrixAlgebra (matId matId_at subst_matId)
open SpreadCodedPAdicIntegrality (matIntegral_matId matDivisible_of_same)
open GaussianRationalMatrixFiniteSums (matrixProduct product_lookup subst_matrixProduct)
open GaussianScalarIdentityDeterminant (identityEntries subst_identityEntries identity_entry_at)
open GaussianRationalSquareInverse (left_identity right_identity)
open GaussianRationalTransposeRank (full)
open GaussianRationalRowElimination (shape subst_shape)
open GaussianScalarDeterminant (scalarDet subst_scalarDet)
open GaussianScalarDeterminantDeficiency (full_rank_of_nonzero)
open TerminalLatticePolynomial (inversePair exactTraces annihilator adjusted subst_adjusted)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def stable (p B A s : PTm n) :=
  Fm.ex (matIntegral (Syn.shift p) (var 0) (Syn.shift s) (Syn.shift s) ⋏
    same (rightMap (Syn.shift A) (Syn.shift B) (Syn.shift s) (Syn.shift s) (Syn.shift s))
      (rightMap (Syn.shift B) (var 0) (Syn.shift s) (Syn.shift s) (Syn.shift s)) (Syn.shift s) (Syn.shift s))
ipra_subst stable [Syn.subst_shift,Syn.shift_subst]

theorem preserve {p B A s X : PTm n} (hx : Γ ⊢[PRAAx] matIntegral p X s s)
    (h : Γ ⊢[PRAAx] same (rightMap A B s s s) (rightMap B X s s s) s s) :
    Γ ⊢[PRAAx] stable p B A s := by
  refine .exI X ?_
  simpa only [Fm.subst_and,subst_matIntegral,subst_same,subst_rightMap,Syn.subst_inst_shift,Syn.subst_var,
    Syn.inst_zero] using Prf.andI hx h

theorem conjugate_integral (p B A s : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] shape B s s) (e : Γ ⊢[PRAAx] neg (scalarDet B s ≐ qzero))
    (g : Γ ⊢[PRAAx] stable p B A s) :
    Γ ⊢[PRAAx] matIntegral p (conjugate (dual B s) A B s s) s s := by
  have l := (inverse B s h e).andE₁
  ipra_obtain w := g with [hp,l] using [Fermat.subst_prime,subst_same,subst_matId,subst_rightMap,
    subst_dual,subst_conjugate,subst_matIntegral]
  refine matDivisible_of_same (chain (assoc _ _ _ _ _ _ _) (chain (pre _ _ w.andE₂)
    (chain (flip (assoc _ _ _ _ _ _ _)) (post _ _ l)))) ?_
  exact matIntegral_rightMap hp (matIntegral_matId _ _ hp) w.andE₁

#print axioms preserve
#print axioms conjugate_integral

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeBlocks
