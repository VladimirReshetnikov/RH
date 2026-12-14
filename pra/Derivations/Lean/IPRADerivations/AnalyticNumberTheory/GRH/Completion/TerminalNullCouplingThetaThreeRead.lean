import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaThreeNetwork
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaNetworkRead

/-! # The four-site coefficient read in a generated model

For any positive degree below the cutoff and any prefactor, read
every word and coordinate with the existing decoder. All inputs
other than the prefactor are computed from the network parameters. -/

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Analysis
open Primes (prime)
open MinorSubst (volume)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Algebra
open TerminalJetExponential (scales)
open MinorSubst (degreeWord)
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalModelGuard (theory maximal)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item)
open GaussianRationalSyntheticBounds (natCode)
open RationalArithmetic (multiply)
open RationalDeterminantPrimeIntegral (integral)
open TerminalModelNumerals (Generated)
open HeckeColengthResidueSums (scalarVector)
open TerminalJetExponential (inertDegree)
open LeanProofs.IPRA.PTm (num)
open LeanProofs.IPRA.Foundations.NumeralPrimes (prime_num not_dvd_num)
open ModularArithmetic (primePowerInverse)

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable {M : PRAModel} {x : M.V}

theorem three_conditions (a : FamilyNetwork 1) (b d S s t : PTm 1)
    (hd : le one d ∈ theory M x) (cut : lt d (pw (num 3) a.r) ∈ theory M x) :
    let z := threeNetwork a
    let p : PTm 1 := num 3
    let q := pw p (d+d)
    let D := inertDegree p
    let u := pred q * primePowerInverse p (d+d) two
    let R := weightedRoot q p u
    let L := actionScalar q D R S
    let V := scalarVector q D (pred q) (L two)
    let data := threeResult a b d S s t
    prime p ∈ theory M x ∧ z.permutation ∈ theory M x ∧ scales p D D (p+one) ∈ theory M x ∧
      networkProjection z b D D d R S (L u) V data.1 data.2 ∈ theory M x := by
  intro z p q D u R L V data
  have ctx := prepend hd (prepend cut (by simp [Uses] : Uses (theory M x) []))
  let Δ := [le one d, lt d (pw (num 3) a.r)]
  have hp : Δ ⊢[PRAAx] prime p := prime_num 3 1 (by decide) (by decide) (by decide)
  have h5 : Δ ⊢[PRAAx] neg (dvd p (num 5)) :=
    .impI (not_dvd_num 5 3 (by decide) (by decide) (.eqRefl _) .hyp0)
  have routes := cyclotomic_routes { a with p := p, edges := positiveGaps two a.r }
    (num 5) (num 5) (num 5) hp (.eqRefl _) h5
  exact ⟨close (maximal M x) ctx hp, close (maximal M x) ctx routes.andE₁,
    close (maximal M x) ctx (TerminalJetExponential.inert p hp),
    close (maximal M x) ctx (three_network a b d S s t (item ctx 0) (item ctx 1))⟩

theorem three_read (a : FamilyNetwork 1) (gen : Generated M x) (b d S s t W j l : PTm 1)
    (hd : le one d ∈ theory M x) (cut : lt d (pw (num 3) a.r) ∈ theory M x)
    (hj : degreeWord d (volume (threeNetwork a).Q b a.m) j d ∈ theory M x)
    (hl : lt l (inertDegree (num 3)) ∈ theory M x) :
    let z := threeNetwork a
    let p : PTm 1 := num 3
    let q := pw p (d+d)
    let D := inertDegree p
    let u := pred q * primePowerInverse p (d+d) two
    let R := weightedRoot q p u
    let L := actionScalar q D R S
    let V := scalarVector q D (pred q) (L two)
    let data := threeResult a b d S s t
    let X := MonicBasis.basis q D one
    let A := sourceJet z b d D R S W data.2
    let W' := networkWords z b D D (p+one) d R S (L u) V W data.1 data.2
    (normalizedRead p D d (volume z.Q b z.m) D R S X V A j l ≐
      coefficient z b D d D R S X V W' data.1 j l) ∈ theory M x := by
  intro z p q D u R L V data X A W'
  obtain ⟨hp,perm,scale,proj⟩ := three_conditions a b d S s t hd cut
  exact network_coefficient z gen b D D (p+one) d R S (L u) V W data.1 data.2 j l
    hp perm scale proj hj hl

#print axioms three_conditions
#print axioms three_read

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
