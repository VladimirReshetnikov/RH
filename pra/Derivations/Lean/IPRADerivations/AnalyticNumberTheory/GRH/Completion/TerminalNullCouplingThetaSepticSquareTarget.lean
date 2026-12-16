import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaSepticSquareGridRead
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaUnitAction
import IPRADerivations.Algebra.FiniteSeries.RationalUnscaledTarget

/-! # Recover top-degree coefficients inside the quartic algebra

Keep all four blocks throughout the exponential calculation. The
parameter still has degree D. The only word-dependent premise after
selecting the prefactor is an equality of rational coefficients. -/

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.PolynomialWords (noRoot)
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
open MonicCoefficients (fourthRelation fourth_relation_lt fourthParameter)

variable {n : ℕ} {Γ : List (Fm PTm n)}

open LeanProofs.IPRA.Foundations.NumeralPrimes (num_le)
open ModularArithmetic (primePowerInverse)
open Coefficients

open LeanProofs.IPRA.Analysis.RationalPolynomialPrimeIntegral (coefficients)

open LeanProofs.IPRA.Analysis
open RationalGaussianEmbedding (scalarZero)
open RationalNaturalFractions (unitWeight)
open RationalArithmetic (multiply)
open RationalDeterminantPrimeIntegral (integral)
open GaussianRationalSyntheticBounds (natCode)

theorem septic_square_target (p : PTm n) (prime : Γ ⊢[PRAAx] Primes.prime p)
    (mod4 : Γ ⊢[PRAAx] rem p (num 4) ≐ one) (ns : Γ ⊢[PRAAx] noRoot p (num 7))
    (a : FamilyNetwork n) (b d s t u β x Z I U V : PTm n) (hd : Γ ⊢[PRAAx] le one d)
    (index : Γ ⊢[PRAAx] squareIndex p d s t u β x) :
    let D := inertDegree p
    let F := two*(two*D)
    let k := d+d
    let q := pw p k
    let δ := pred q * num 63
    let P := fourthRelation q p D s u δ
    let X := fourthParameter q p D s t u δ
    let z := squareNetwork a p
    let L := volume z.Q b z.m
    let T := tracedSum logProgram q F P t d L z.Q D (ReducedResidues.labels D)
      (frameInverse p D one) (b*z.m) (D*(one*one)) x
    (Γ ⊢[PRAAx] coeffPower q F P t X D ≐ coeffScale q F p U) →
    (Γ ⊢[PRAAx] coeffMul q F P t U V ≐ coeffUnit q F P t) →
    (Γ ⊢[PRAAx] orbitSeed p k F P t Z D) →
    (Γ ⊢[PRAAx] coefficients p I (FiniteSeries.wordBlock d L)) →
    ∃ W : PTm n, ∀ e j G : PTm n,
      let B := extendedSource p d L F P t X (wordTable d L q F W) T
      let i := FiniteSeries.wordIndex d L e d
      let raw := squareGridRead a p b d I e
      Γ ⊢[PRAAx] degreeWord d L e d ⟶
        ((d ≐ num 4*j ⋏ G ≐ unitWeight raw (pw (num 28) j)) ⋎ (raw ≐ scalarZero ⋏ G ≐ scalarZero)) ⟶
        (integral p (multiply (natCode q) G) ⋏
          coeffMul q F P t (degreeFactor q F P t X V D d) (entry B i) ≐ clearedScalar p d F P t G) := by
  intro D F k q δ P X z L T root inv orbit hI
  have hk := le_trans hd (le_add_right d d)
  have hq := le_trans prime.andE₁ (le_base_pw hk)
  have hD := inert_degree p prime.andE₁
  have hJ := le_trans Common.one_le_two (doubled_degree D (le_trans Common.one_le_two hD))
  have hF := le_trans Common.one_le_two (doubled_degree (two*D) hJ)
  have ht := fourth_relation_lt q p D s u δ (le_trans Common.one_le_two hq)
  obtain ⟨v, hv, grid⟩ := septic_square_grid_read p prime mod4 ns d s t u β x hd index
  let w := coeffScale q F (primePowerInverse p k (num 28)) (coeffPower q F P t v (num 3))
  let A := TableRing.monicFourthRoot p k D s t u δ
  let Y := curveSeries p k F P t X d A (TableRing.quadraticWeight q F p β)
  let C := integralWordTable p k F P t X d L I
  let J := wordPreimage q F P t d L w (wordTable d L q F C)
  let M := fourierForms q F P t Z D z.Q b z.m (ReducedResidues.labels D) (frameInverse p D one)
  let H := fourierWeights D b z.m (D*(one*one))
  let W := correctionPrefactor logProgram p F P t X d L J ((b*z.m)*D) H Y M x
  refine ⟨W, ?_⟩
  intro e j G B i raw
  have read := (grid a b zero Z I orbit hI).2 e
  have cop := septic_square_unit_at p prime mod4 ns
  have dim := le_trans Common.one_le_two hD
  ipra_enter [word,value] with [prime,hd,hF,ht,dim,cop,root,inv,hv,read]
  exact unscaled_product_target p F P t D X U V d L v w (num 4) (num 28) _ _ e j raw G
    prime hd hF ht dim (num_le (a := 1) (b := 28) (by decide)) cop word root inv
    hv.andE₂ hv.andE₁ (read.impE word) value

#print axioms septic_square_target

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
