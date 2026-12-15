import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaSepticSquareNetwork
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaNetworkRead

/-! # Simultaneous quartic word reads in a generated model

Choose the root, program and edge data before the word or coordinate.
The input prefactor is arbitrary. The statement concerns the local
source jet and does not identify it with a global target. -/

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra.DividedPowers
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.NumeralPrimes (num_prime)
open LeanProofs.IPRA.PTm (num)
open MinorSubst (volume degreeWord)
open TerminalModelGuard (theory maximal)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item)
open TerminalModelNumerals (Generated)
open HeckeColengthResidueSums (scalarVector)
open ExponentialScales (inertDegree)
open ModularArithmetic (primePowerInverse)
open MonicCoefficients (fourthRelation)
open Coefficients

variable {M : PRAModel} {x : M.V}

theorem septic_square_read {p₀ : ℕ} (hp : p₀.Prime)
    (residue : p₀ % 28 = 5 ∨ p₀ % 28 = 13 ∨ p₀ % 28 = 17)
    (a : FamilyNetwork 1) (gen : Generated M x) (d s t : PTm 1)
    (hd : le one d ∈ theory M x) (cut : lt d (pw (num p₀) a.r) ∈ theory M x) :
    let p := (num p₀ : PTm 1)
    let D := inertDegree p
    let F := two*(two*D)
    let z := squareNetwork a p
    let k := d+d
    let q := pw p k
    let δ := pred q * num 63
    ∃ m Z v : PTm 1,
      let u := pred q * primePowerInverse p k m
      let R := weightedRoot q p u
      let P := fourthRelation q p D s u δ
      let A := TableRing.monicFourthRoot p k D s t u δ
      let H := curveHistory q F P t A (coeffZero q F) d
      let C := coeffScale p F one (inst2 readX (pred p) H)
      neg (rem m p ≐ zero) ∈ theory M x ∧ orbitSeed p k F P t Z D ∈ theory M x ∧
      ∀ (b S W : PTm 1),
        let L := actionScalar q D R S
        let V := scalarVector q D (pred q) (L m)
        let data := squareResult a p b d S s u v C
        let X := MonicBasis.basis q D one
        let Y := sourceJet z b d D R S W data.2
        let W' := networkWords z b D D (p+one) d R S (L u) V W data.1 data.2
        ∀ (j l : PTm 1), degreeWord d (volume z.Q b z.m) j d ∈ theory M x →
          lt l D ∈ theory M x →
          (normalizedRead p D d (volume z.Q b z.m) D R S X V Y j l ≐
            coefficient z b D d D R S X V W' data.1 j l) ∈ theory M x := by
  intro p D F z k q δ
  have ctx := prepend hd (prepend cut (by simp [Uses] : Uses (theory M x) []))
  let Δ := [le one d, lt d (pw p a.r)]
  have prime := num_prime (Γ := Δ) hp
  obtain ⟨m, hm, choose⟩ := septic_square_network (Γ := Δ) hp residue
  obtain ⟨Z, v, _, orbit, _, realize⟩ := choose d s t (item ctx 0)
  refine ⟨m, Z, v, ?_⟩
  intro u R P A H C
  refine ⟨close (maximal M x) ctx hm, close (maximal M x) ctx orbit, ?_⟩
  intro b S W L V data X Y W' j l hj hl
  have pack := realize a b S (item ctx 1)
  exact network_coefficient z gen b D D (p+one) d R S (L u) V W data.1 data.2 j l
    (close (maximal M x) ctx prime) (close (maximal M x) ctx pack.andE₁)
    (close (maximal M x) ctx (ExponentialScales.inert p prime))
    (close (maximal M x) ctx pack.andE₂) hj hl

#print axioms septic_square_read

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
