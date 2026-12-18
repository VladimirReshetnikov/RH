import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeProjectionOperators

/-! # Use one local operator per prime and paired index

Index the operator by exactly the arguments of the test-pairing
bounds. The prime-dependent input and target lattices are shared. -/

set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight.Projection

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SubstitutionRetraction (paired coordinates)
open FactorVector (subst_dvd)
open Fermat (subst_prime)
open GaussianRationalRowIndependence (subst_transpose)
open GRH.SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)
open Primes (prime)
open RationalDeterminantPrimeIntegral (subst_integral)
open RationalFullRankSolver (subst_fullColumns)
open RationalLocalClearing (subst_restrictionCost)
open RationalMatrixAlgebra (subst_matEq subst_matMul subst_integralRect)
open RationalMatrixTraceAndProjectors (subst_metricProjector subst_metricGram)
open RationalMetricPairing (subst_pairing subst_testProduct)
open RationalPrimeValuation (subst_nonzero)
open RationalScalarDeterminantGaussianEmbedding (subst_determinant)
open private unshift from IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeSpecialization

theorem subst_checks_at {n m : ℕ} (σ : Fin n → PTm m)
    (A : Projection 2) (i x p D : PTm n) :
    ((A.atEntry i x).checks p D).subst σ =
      (A.atEntry (Syn.subst σ i) (Syn.subst σ x)).checks (Syn.subst σ p) (Syn.subst σ D) := by
  simp only [checks,geometry,inputs,gram,cross,cost,atEntry,Fm.subst_and,Fm.subst_or,
    subst_dvd,pw,subst_ap2,subst_restrictionCost,subst_metricProjector,subst_nonzero,
    subst_integral,subst_determinant,subst_pairing,subst_metricGram,subst_testProduct,
    subst_fullColumns,subst_matEq,subst_matMul,subst_integralRect,subst_transpose,subst_inst2]

def operators (A : Projection 2) (N D : PTm 1) (C W : PTm 2) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶ prime (var 0) ⟶
    let P := A.atEntry (fstT (var 1)) (pairT (var 0) (sndT (var 1)))
    P.setup (var 0) ⋏ P.clears (var 0) (Syn.shift D) C W)

variable {Γ : List (Fm PTm 1)} {s : Scale} {u f C W : PTm 2} {A : Projection 2}
  {m D d g S : PTm 1}

theorem tests_of_operators
    (op : indexed Γ m ⊢[PRAAx] A.operators s.index.N (atIndex D) C W)
    (pair : indexed Γ m ⊢[PRAAx] pairedTests s.index A u f d g S) :
    Γ ⊢[PRAAx] A.tests m s.N D := by
  refine .allI (.impI ?_)
  apply paired.mp
  rw [Fm.subst_all,Fm.subst_imp,subst_lt,Fm.subst_imp,subst_prime,subst_checks_at]
  have eq : Syn.subst (Syn.up coordinates) (Syn.shift (Syn.shift s.N)) =
      Syn.shift s.index.N := by
    change _ = Syn.shift (atIndex s.N)
    rw [← unshift,Syn.shift_subst,Syn.subst_shift]
    rfl
  have fst : Syn.up coordinates 1 = fstT (var 1) := by
    change Syn.shift (fstT (var 0 : PTm 1)) = _
    rw [Syn.shift,subst_fstT,Syn.subst_var]
    rfl
  have snd : Syn.up coordinates 2 = sndT (var 1) := by
    change Syn.shift (sndT (var 0 : PTm 1)) = _
    rw [Syn.shift,subst_sndT,Syn.subst_var]
    rfl
  have den : scalarAt D (sndT (var 1 : PTm 2)) = Syn.shift (atIndex D) := by
    simp only [atIndex,Syn.shift,subst_scalarAt,subst_sndT,Syn.subst_var]
    rfl
  simp only [eq,subst_pairT,subst_scalarAt,Syn.subst_var,fst,snd,
    show Syn.up coordinates 0 = var 0 from rfl,den]
  refine .allI (.impI (.impI ?_))
  have h := (op.allOpen.wk.wk.impE Prf.hyp1).impE Prf.hyp0
  have g := (pair.allOpen.wk.wk.impE Prf.hyp1).impE Prf.hyp0
  exact checks_of_operator Prf.hyp0 (geometry_of_pair Prf.hyp0 h.andE₁ g) h.andE₂

#print axioms tests_of_operators

end LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight.Projection
