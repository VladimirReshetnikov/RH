import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaThreeTable
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaObservedNetwork
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaCyclotomicSites

/-! # The period-five network at three with a computed exponent

Use the four primitive labels and their permutations. Both the base
edge table and the base exponent are computed after the Fourier sum.
The theorem concerns the network projection. The comparison with
the global coefficients is a separate requirement. -/

set_option autoImplicit false
set_option maxHeartbeats 2850000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.PTm (num)
open LeanProofs.IPRA.Foundations.NumeralPrimes (prime_num)
open TerminalJetExponential (inertDegree)
open ModularArithmetic (primePowerInverse)
open Primes (prime)
open Coefficients
open LeanProofs.IPRA.Algebra
open MinorSubst (volume)
open ModularArithmetic (frameInverse)
open LeanProofs.IPRA.Foundations.NumeralPrimes (not_dvd_num num_le)
open HeckeColengthResidueSums (scalarVector)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def threeNetwork (a : FamilyNetwork n) :=
  cyclotomicNetwork { a with p := num 3, edges := positiveGaps two a.r } (num 5)

def threeResult (a : FamilyNetwork n) (b d S s t : PTm n) : PTm n × PTm n :=
  let p : PTm n := num 3
  let H : PTm n := num 5
  let k := d+d
  let q := pw p k
  let D := inertDegree p
  let F := two*(two*D)
  let z := threeNetwork a
  let L := volume z.Q b z.m
  let K := TerminalVacuumCyclotomicPrimitiveLabels.labels H
  let u := pred q * primePowerInverse p k two
  let P := quarticRelation q p D s u
  let r := residueRelation q p F P
  let x := quarticData q p D s t u
  let y := quarticReturn q p D S s u
  let h := threeCoefficients d S s
  let C := inst2 (coeffChain quarticEmbedding projectBody) h.2 (pairT x (pairT p F))
  let Z := quarticFifth q p D k s t
  let M := fourierForms q F P t Z H z.Q b z.m K (frameInverse p H one)
  let W := fourierWeights H b z.m (H*(one*one))
  let Y := observedSum quarticRetraction threeProgram q F P t d L M ((b*z.m)*H) W y (pairT h.1 x)
  let Λ := returnedTable (coeffChain quarticRetraction projectBody) p F d z.r (pairT y (pairT p D))
    (inertTable p F r t z.r C (unit (monicPacket p F r t)))
  (Λ,Y)

theorem three_network (a : FamilyNetwork n) (b d S s t : PTm n)
    (hd : Γ ⊢[PRAAx] le one d) (hr : Γ ⊢[PRAAx] le a.r d)
    (cut : Γ ⊢[PRAAx] lt d (pw (num 3) a.r)) :
    let p : PTm n := num 3
    let q := pw p (d+d)
    let D := inertDegree p
    let u := pred q * primePowerInverse p (d+d) two
    let R := weightedRoot q p u
    let L := actionScalar q D R S
    let V := scalarVector q D (pred q) (L two)
    let data := threeResult a b d S s t
    Γ ⊢[PRAAx] networkProjection (threeNetwork a) b D D d R S (L u) V data.1 data.2 := by
  intro p q D u R L V data
  let H : PTm n := num 5
  let F := two*(two*D)
  let P := quarticRelation q p D s u
  let r := residueRelation q p F P
  let x := quarticData q p D s t u
  let y := quarticReturn q p D S s u
  let h := threeCoefficients d S s
  let C := inst2 (coeffChain quarticEmbedding projectBody) h.2 (pairT x (pairT p F))
  let Z := quarticFifth q p D (d+d) s t
  let K := TerminalVacuumCyclotomicPrimitiveLabels.labels H
  have hp : Γ ⊢[PRAAx] prime p := prime_num 3 1 (by decide) (by decide) (by decide)
  have hH : Γ ⊢[PRAAx] le one H := num_le (a := 1) (b := 5) (by decide)
  have h5 : Γ ⊢[PRAAx] neg (dvd p H) :=
    .impI (not_dvd_num 5 3 (by decide) (by decide) (.eqRefl _) .hyp0)
  have h1 : Γ ⊢[PRAAx] neg (dvd p one) :=
    .impI (not_dvd_num 1 3 (by decide) (by decide) (.eqRefl _) .hyp0)
  have norm := ModularArithmetic.frame_normalization p H H H one hp (.eqRefl _) h5 h1
  have routes := cyclotomic_routes { a with p := p, edges := positiveGaps two a.r }
    H H H hp (.eqRefl _) h5
  have packet := (three_coefficients d S s hd).andE₁
  have maps := quartic_split_linear q p D S s t u packet.andE₂.andE₁ inert_three_width
  have split := maps.andE₁
  have lin := linear_reduction_of_return _ _ _ _ _ _ _ _ _ _ _ maps.andE₂.andE₁
    split.andE₂.andE₂.andE₂.andE₂
  have low : Γ ⊢[PRAAx] correctionOrder slopeProgram q D h.1 := slope_program_order _ _ _ _ _ _ _ _
  have ord := correction_chain slopeProgram quarticEmbedding q D R S F P t h.1 x low split.andE₂.andE₂.andE₁
  have root := quartic_separation q (d+d) s t (le_trans hd (le_add_right d d)) (.eqRefl _)
  exact observed_network quarticRetraction threeProgram (threeNetwork a) b d D D R S (L u) V F P t t Z H K
    (frameInverse p H one) (H*(one*one)) y (pairT h.1 x) C (unit (monicPacket p F r t))
    rfl hp routes.andE₁ hr cut hH routes.andE₂.andE₂ routes.andE₂.andE₁ norm
    packet split.andE₁ split.andE₂.andE₁ root lin ord (three_table d S s t hd)

#print axioms three_network

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
