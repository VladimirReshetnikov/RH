import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaSepticSquareRescale
import IPRADerivations.Algebra.DividedPowers.SepticGridPower

/-! # Read the rescaled quartic exponential source in rational coordinates

The prefactor is computed once for the entire top degree. The rational
value uses no auxiliary extension data. The return statement concerns
the exponent, before taking its exponential. -/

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

open LeanProofs.IPRA.Foundations.NumeralPrimes (num_prime)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open ModularArithmetic (primePowerInverse)
open Coefficients

open LeanProofs.IPRA.Analysis.RationalPolynomialPrimeIntegral (coefficients)

def squareGridRead (a : FamilyNetwork n) (p b d A e : PTm n) :=
  let z := squareNetwork a p
  let L := volume z.Q b z.m
  let D := inertDegree p
  let G := septicGrid p d L z.Q (ReducedResidues.labels D) (frameInverse p D one) (b*z.m)
  wordPowerRead d L (rationalWordTable d L A) G (D*(one*one)) e d

theorem septic_square_grid_read {p₀ : ℕ} (hp : p₀.Prime)
    (residue : p₀ % 28 = 5 ∨ p₀ % 28 = 13 ∨ p₀ % 28 = 17)
    (d s t u β x : PTm n) (hd : Γ ⊢[PRAAx] le one d)
    (index : Γ ⊢[PRAAx] squareIndex (num p₀) d s t u β x) :
    let p := (num p₀ : PTm n)
    let D := inertDegree p
    let F := two*(two*D)
    let k := d+d
    let q := pw p k
    let δ := pred q * num 63
    let P := fourthRelation q p D s u δ
    let X := fourthParameter q p D s t u δ
    let A := TableRing.monicFourthRoot p k D s t u δ
    let Y := curveSeries p k F P t X d A (TableRing.quadraticWeight q F p β)
    ∃ v : PTm n,
      let w := coeffScale q F (primePowerInverse p k (num 28)) (coeffPower q F P t v (num 3))
      (Γ ⊢[PRAAx] coeffPower q F P t v (num 4) ≐ coeffScale q F (num 28) (coeffUnit q F P t) ⋏
        coeffMul q F P t w v ≐ coeffUnit q F P t) ∧
      ∀ (a : FamilyNetwork n) (b S Z I : PTm n), (Γ ⊢[PRAAx] orbitSeed p k F P t Z D) →
      let z := squareNetwork a p
      let L := volume z.Q b z.m
      let K := ReducedResidues.labels D
      let c := frameInverse p D one
      let r := D*(one*one)
      let H := (b*z.m)*D
      let M := fourierForms q F P t Z D z.Q b z.m K c
      let W := fourierWeights D b z.m r
      let T := tracedSum logProgram q F P t d L z.Q D K c (b*z.m) r x
      let y := fourthReturn q p D S s u δ
      let C := integralWordTable p k F P t X d L I
      let J := wordTable d L q F C
      let V := wordPreimage q F P t d L w J
      let U := correctionPrefactor logProgram p F P t X d L V H W Y M x
      let B := extendedSource p d L F P t X (wordTable d L q F U) T
      let N := wordLength d L
      (Γ ⊢[PRAAx] coefficients p I (FiniteSeries.wordBlock d L)) →
      (Γ ⊢[PRAAx] jetMap quarticRetraction N y T ≐ squareTrace a p b d S s u x) ∧
      ∀ e : PTm n,
        let i := FiniteSeries.wordIndex d L e d
        Γ ⊢[PRAAx] degreeWord d L e d ⟶
          scaledEntry p k F P t X d (squareGridRead a p b d I e)
          (entry (wordRescale q F P t d L v B) i) := by
  intro p D F k q δ P X A Y
  have prime := num_prime (Γ := Γ) hp
  have hk := le_trans hd (le_add_right d d)
  have hq := le_trans prime.andE₁ (le_base_pw hk)
  have hD := inert_degree p prime.andE₁
  have hJ := le_trans Common.one_le_two (doubled_degree D (le_trans Common.one_le_two hD))
  have hF := le_trans Common.one_le_two (doubled_degree (two*D) hJ)
  have ht := fourth_relation_lt q p D s u δ (le_trans Common.one_le_two hq)
  obtain ⟨v,hv,rescale⟩ := septic_square_rescale hp residue d s t u β x hd index
  refine ⟨v,hv,?_⟩
  intro a b S Z I orbit z L K c r H M W T y C J V U B N hI
  have grid := rescale a b S Z C orbit
  refine ⟨grid.1, ?_⟩
  intro e i
  have h3 : 3 ≤ p₀ := by omega
  have fit : Γ ⊢[PRAAx] le L (z.Q*(b*z.m)) :=
    le_congr (mul_assoc _ _ _).eqSymm (.eqRefl _) (le_refl _)
  have hr := Common.one_le_mul D (one*one) (le_trans Common.one_le_two hD)
    (Common.one_le_mul _ _ (le_refl one) (le_refl one))
  refine .impI ?_
  have word : degreeWord d L e d :: Γ ⊢[PRAAx] degreeWord d L e d := .hyp0
  exact scaled_entry_congr (.eqRefl _) ((grid.2 e).wk.impE word)
    (septic_grid_power p k F P t Z X d L z.Q K c (b*z.m) I r e d prime.wk (LeanProofs.IPRA.Foundations.NumeralPrimes.num_le h3)
      hk.wk hF.wk ht.wk fit.wk hI.wk hr.wk word (le_refl d) orbit.wk)

#print axioms septic_square_grid_read

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
