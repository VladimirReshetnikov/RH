import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaWeightedSource
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaSepticSquareNetwork

/-! # One quartic exponent for every target

The cyclic trace computes the exponent without the auxiliary
Fourier root. The local tables are fixed before introducing the
global coefficient program or the number of copies. -/

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra.DividedPowers
open DividedPowers.Cleared (squareIndex)
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.NumeralPrimes (num_prime)
open LeanProofs.IPRA.PTm (num)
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

def squareExponent (a : FamilyNetwork 1) (p b d s m v S : PTm 1) :=
  let q := pw p (d+d)
  let u := pred q * primePowerInverse p (d+d) m
  squareTrace a p b d S s u v

theorem septic_square_comparison {p₀ : ℕ} (hp : p₀.Prime)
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
    ∃ m Z v β : PTm 1,
      let u := pred q * primePowerInverse p k m
      let R := weightedRoot q p u
      let P := fourthRelation q p D s u δ
      let A := TableRing.monicFourthRoot p k D s t u δ
      let H := curveHistory q F P t A (coeffZero q F) d
      let C := coeffScale p F one (inst2 readX (pred p) H)
      neg (rem m p ≐ zero) ∈ theory M x ∧ orbitSeed p k F P t Z D ∈ theory M x ∧
      squareIndex p d s t u β v ∈ theory M x ∧ z.permutation ∈ theory M x ∧
      (∀ b S : PTm 1,
        let L := actionScalar q D R S
        let V := scalarVector q D (pred q) (L m)
        let data := squareResult a p b d S s u v C
        networkProjection z b D D d R S (L u) V data.1 (squareExponent a p b d s m v S)
          ∈ theory M x) ∧
      ∀ (b : PTm 1) (G : PTm 2),
        weightedSource z (theory M x) b d m (squareExponent a p b d s m v) G →
        comparison z (theory M x) b D d G := by
  intro p D F z k q δ
  have ctx := prepend hd (prepend cut (by simp [Uses] : Uses (theory M x) []))
  let Δ := [le one d, lt d (pw p a.r)]
  have prime := num_prime (Γ := Δ) hp
  obtain ⟨m, hm, choose⟩ := septic_square_network (Γ := Δ) hp residue
  obtain ⟨Z, v, β, orbit, index, realize⟩ := choose d s t (item ctx 0)
  refine ⟨m, Z, v, β, ?_⟩
  intro u R P A H C
  have perm := close (maximal M x) ctx (realize a zero zero (item ctx 1)).andE₁
  refine ⟨close (maximal M x) ctx hm, close (maximal M x) ctx orbit,
    close (maximal M x) ctx index, perm, ?_, ?_⟩
  · intro b S L V data
    exact close (maximal M x) ctx (realize a b S (item ctx 1)).andE₂
  · intro b G src
    refine comparison_of_weighted_source z gen b d m (squareExponent a p b d s m v) G src ?_
    intro _ S
    have pack := realize a b S (item ctx 1)
    exact ⟨close (maximal M x) ctx prime, perm,
      close (maximal M x) ctx (ExponentialScales.inert p prime),
      (squareResult a p b d S s u v C).1, close (maximal M x) ctx pack.andE₂⟩

#print axioms septic_square_comparison

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
