import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaSepticSquareGrid
import IPRADerivations.Algebra.FiniteSeries.MatrixResidualRescale
import IPRADerivations.Algebra.DividedPowers.SepticSquareSeries

/-! # A single change of variable for all words on the quartic grid

Choose the scale before the network, the number of copies, the residual
table or the Fourier root. Only the returned trace is linear. -/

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

theorem septic_square_rescale {p₀ : ℕ} (hp : p₀.Prime)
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
    let E := scaledRationalSeries p k F P t X d (septicRationalSeries d)
    ∃ v : PTm n,
      let w := coeffScale q F (primePowerInverse p k (num 28)) (coeffPower q F P t v (num 3))
      (Γ ⊢[PRAAx] coeffPower q F P t v (num 4) ≐ coeffScale q F (num 28) (coeffUnit q F P t) ⋏
        coeffMul q F P t w v ≐ coeffUnit q F P t) ∧
      ∀ (a : FamilyNetwork n) (b S Z C : PTm n), (Γ ⊢[PRAAx] orbitSeed p k F P t Z D) →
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
      let J := wordTable d L q F C
      let V := wordPreimage q F P t d L w J
      let U := correctionPrefactor logProgram p F P t X d L V H W Y M x
      let B := extendedSource p d L F P t X (wordTable d L q F U) T
      let N := wordLength d L
      let G := matrixProduct q F P t d L H M E
      let O := jetMul q F P t N (wordDilation q F d L p J) (jetPower q F P t N G r)
      (Γ ⊢[PRAAx] jetMap quarticRetraction N y T ≐ squareTrace a p b d S s u x) ∧
      ∀ e : PTm n,
        let i := FiniteSeries.wordIndex d L e d
        Γ ⊢[PRAAx] degreeWord d L e d ⟶
          entry (wordRescale q F P t d L v B) i ≐ entry O i := by
  intro p D F k q δ P X A Y E
  have prime := num_prime (Γ := Γ) hp
  have hk := le_trans hd (le_add_right d d)
  have hq := le_trans prime.andE₁ (le_base_pw hk)
  have hD := inert_degree p prime.andE₁
  have hJ := le_trans Common.one_le_two (doubled_degree D (le_trans Common.one_le_two hD))
  have hF := le_trans Common.one_le_two (doubled_degree (two*D) hJ)
  have ht := fourth_relation_lt q p D s u δ (le_trans Common.one_le_two hq)
  have root := septic_extension_root hp residue k D s t u d hk hD
  obtain ⟨v, hv⟩ := septic_square_series hp residue k F P t X d A _ hk hd hF ht index.andE₁ root
  refine ⟨v, .andI hv.andE₁ hv.andE₂.andE₁, ?_⟩
  intro a b S Z C orbit z L K c r H M W T y J V U B N G O
  have grid := septic_square_grid a p b d S s t u β x Z V prime hd index orbit
  refine ⟨grid.1, ?_⟩
  intro e i
  refine .impI ?_
  have word : degreeWord d L e d :: Γ ⊢[PRAAx] degreeWord d L e d := .hyp0
  have top := (septic_square_grid a p b d S s t u β x Z V prime.wk hd.wk index.wk orbit.wk).2 e word
  have hi := word_index_lt d L e d word (le_refl d)
  refine (word_rescale_entry_congr q F P t d L v hi top).eqTrans ?_
  exact entry_congr (rescale_matrix_residual q F P t p d L v _ D (b*z.m) M Y E C r
    hq.wk hF.wk ht.wk hv.andE₂.andE₁.wk hv.andE₂.andE₂.wk) (.eqRefl i)

#print axioms septic_square_rescale

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
