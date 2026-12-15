import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaSepticSquareNetwork
import IPRADerivations.Algebra.FiniteSeries.CorrectedCyclicProduct

/-! # The product on the quartic grid and the exponent returned to the network

The prefactor uses the corrected curve, the Fourier rows and one residual
table. Both the trace in the extension and the exponent in the base
are independent of the Fourier root. Only the trace is returned linearly. -/

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra.DividedPowers
open DividedPowers.Cleared
open LeanProofs.IPRA.PTm (num)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open ExponentialScales (inertDegree inert_degree)
open ModularArithmetic (frameInverse)
open MinorSubst (volume degreeWord)
open LeanProofs.IPRA.Algebra.FiniteAlgebra (doubled_degree)
open MonicCoefficients (quarticEmbedding quarticRetraction fourthRelation fourthReturn fourth_relation_lt
  fourthParameter fourthData fourth_split_linear)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem septic_square_grid (a : FamilyNetwork n) (p b d S s t u β x Z C : PTm n)
    (hp : Γ ⊢[PRAAx] Primes.prime p) (hd : Γ ⊢[PRAAx] le one d)
    (index : Γ ⊢[PRAAx] squareIndex p d s t u β x) :
    let z := squareNetwork a p
    let L := volume z.Q b z.m
    let D := inertDegree p
    let F := two*(two*D)
    let k := d+d
    let q := pw p k
    let δ := pred q * num 63
    let P := fourthRelation q p D s u δ
    let X := fourthParameter q p D s t u δ
    let A := TableRing.monicFourthRoot p k D s t u δ
    let Y := curveSeries p k F P t X d A (TableRing.quadraticWeight q F p β)
    let K := ReducedResidues.labels D
    let c := frameInverse p D one
    let r := D*(one*one)
    let H := (b*z.m)*D
    let M := fourierForms q F P t Z D z.Q b z.m K c
    let W := fourierWeights D b z.m r
    let T := tracedSum logProgram q F P t d L z.Q D K c (b*z.m) r x
    let y := fourthReturn q p D S s u δ
    let U := correctionPrefactor logProgram p F P t X d L C H W Y M x
    let B := extendedSource p d L F P t X (wordTable d L q F U) T
    (Γ ⊢[PRAAx] orbitSeed p k F P t Z D) →
      (Γ ⊢[PRAAx] jetMap quarticRetraction (wordLength d L) y T ≐ squareTrace a p b d S s u x) ∧
      ∀ e : PTm n, (Γ ⊢[PRAAx] degreeWord d L e d) →
        let i := FiniteSeries.wordIndex d L e d
        Γ ⊢[PRAAx] entry B i ≐ entry (matrixResidual q F P t p d L C H W Y M) i := by
  intro z L D F k q δ P X A Y K c r H M W T y U B orbit
  have hq := le_trans hp.andE₁ (le_base_pw (le_trans hd (le_add_right d d)))
  have hD := inert_degree p hp.andE₁
  have hJ := le_trans Common.one_le_two (doubled_degree D (le_trans Common.one_le_two hD))
  have hF := le_trans Common.one_le_two (doubled_degree (two*D) hJ)
  have ht := fourth_relation_lt q p D s u δ (le_trans Common.one_le_two hq)
  have ext := fourth_split_linear q p D S s t u δ hq hD
  refine ⟨?_, ?_⟩
  · exact linear_traced_sum quarticEmbedding quarticRetraction logProgram
      q D (weightedRoot q p u) S F P t (fourthData q p D s t u δ) y d L z.Q D K c (b*z.m) r x
      ext.andE₁.andE₂.andE₂.andE₁ ext.andE₂.andE₂ ext.andE₂.andE₁
      (hom_nat_scale_at _ _ _ _ _ _ r ext.andE₁.andE₂.andE₂.andE₂.andE₂)
  intro e word
  have fit : Γ ⊢[PRAAx] le L (z.Q*(b*z.m)) :=
    le_congr (mul_assoc _ _ _).eqSymm (.eqRefl _) (le_refl _)
  exact corrected_cyclic_top logProgram p F P t X Z d L z.Q D K c (b*z.m) r C Y x e hp hq hF ht
    hD fit orbit.andE₂.andE₁ index.andE₂.andE₁ index.andE₂.andE₂ word

#print axioms septic_square_grid

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
