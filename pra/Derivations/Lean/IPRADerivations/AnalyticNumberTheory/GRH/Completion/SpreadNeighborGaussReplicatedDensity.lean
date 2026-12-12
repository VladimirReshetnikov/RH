import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborGaussReferenceDensity
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborReplicatedDeterminant

/-! For a repeated integral reference form the only
discriminant test is on one coefficient block. Its determinant
can be much smaller than the determinant of the ambient matrix.
The initial rows must agree in the specified basis. -/

set_option autoImplicit false
set_option maxHeartbeats 250000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSeries.Family

open_ipra
open LeanProofs.IPRA.Analysis

open GaussianRationalHorner (qmul)
open GaussianScalarDeterminant (scalarDet subst_scalarDet)
open SourceCoefficientReductionSignedScalar (signed subst_signed)
open SpreadNeighborIntegral (integer integral subst_integer subst_integral)
open SpreadNeighborIntegralResidue (holds subst_holds)
open SpreadNeighborScalar (residue subst_residue)
open SpreadNeighborDiscriminantDual (coprime subst_coprime)
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (dvd_fact fact_pos)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (gcd_comm_one coprime_dvd_left)
variable {n : ℕ} {Γ : List (Fm PTm n)}

open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalRowIndependence (transpose_lookup)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalPowerAlgebra (qmul_commutative)
open SpreadNeighborSquareShell (trace subst_trace)
open SpreadNeighborAdjugate (factor)
open SpreadNeighborRankWeights (Program)
open SpreadNeighborShellSampling (density)
open Rank.Doubled (selfAdjoint)
open Rank.Cofactor.Stack (stack subst_stack cellAt read_cell)
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel_zero)

open SpreadNeighborRepeatedTrace (presented determinant)
open SourceCoefficientReductionSignedScalar (signed_congr_parts signed_one)
open GaussianReciprocalHorner (qmul_one_right)
open GaussianScalarDeterminant (scalar_det_canonical)

theorem replicated_factor {S C e f m Δ : PTm n} (hf : Γ ⊢[PRAAx] le one f)
    (hc : Γ ⊢[PRAAx] scalarDet C f ≐ signed Δ zero)
    (hs : Γ ⊢[PRAAx] presented S C e f m (f*m)) :
    Γ ⊢[PRAAx] qmul (factor (pairT one zero)) (scalarDet S (f*m)) ≐ signed (pw Δ m) zero := by
  have u : Γ ⊢[PRAAx] factor (pairT one zero) ≐ GaussianRationalSyntheticDivision.qone :=
    (signed_congr_parts (fst_pair _ _) (snd_pair _ _)).eqTrans signed_one
  exact (qmul_commutative _ _).eqTrans ((qmul_congr (.eqRefl _) u).eqTrans
    ((qmul_one_right _ (scalar_det_canonical _ _)).eqTrans (determinant hf hc hs)))

theorem factorial_lower {K : PTm n} (hk : Γ ⊢[PRAAx] le one K) :
    Γ ⊢[PRAAx] le two (fact (succ K)) := by
  have g := Common.one_le_of_pos (Primes.fact_pos (Γ := Γ) K)
  exact le_congr (.eqRefl _) (fact_succ K zero).eqSymm (by ipra_le! with [g,hk])

theorem density_of_repeated (B : Data) (A : Program)
    (Q : PTm 2) (p i x D a R w y S C e Δ : PTm n)
    (hd : Γ ⊢[PRAAx] le one D)
    (hf : Γ ⊢[PRAAx] le one (inst1 B.F y))
    (room : Γ ⊢[PRAAx] le (inst1 B.F y*probeWidth B y) (inst1 B.D y))
    (src : Γ ⊢[PRAAx] SpreadNeighborBox.system B.T B.V (inst1 B.F y) (inst1 B.D y) y)
    (s : Γ ⊢[PRAAx] selfAdjoint B.T (inst1 B.D y) (inst1 B.F y) y)
    (h : Γ ⊢[PRAAx] hitAt B two R w y)
    (parts : Γ ⊢[PRAAx] rows B.T S (probeWidth B y) (inst1 B.F y) y)
    (hc : Γ ⊢[PRAAx] scalarDet C (inst1 B.F y) ≐ signed Δ zero)
    (hs : Γ ⊢[PRAAx] presented S C e (inst1 B.F y) (probeWidth B y) (inst1 B.F y*probeWidth B y))
    (hk : Γ ⊢[PRAAx] le one (inst1 B.K y))
    (hp : Γ ⊢[PRAAx] le one Δ) (unit : Γ ⊢[PRAAx] coprime Δ (fact (succ (inst1 B.K y))))
    (comparison : Γ ⊢[PRAAx] let f := inst1 B.F y
      let J := mainTerm A p i f x D a
      let W := denominator B y
      let T := total (model (primitiveData B)).debit f (inst1 B.K y) y
      le (two*(J*W)) (two*(weighted A Q i x*W)+two*(J*T)+J*W)) :
    Γ ⊢[PRAAx] density A Q p i (inst1 B.F y) x D a := by
  exact density_of_reference B A Q _ _ _ _ _ _ _ _ S (pairT one zero) (pw Δ (probeWidth B y))
    hd hf room src s h parts (replicated_factor hf hc hs) (pw_one_le hp _)
    (PowerResidue.cop_pw (factorial_lower hk) unit _) comparison

#print axioms density_of_repeated

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSeries.Family
