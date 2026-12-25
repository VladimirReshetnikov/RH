import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.ComputedProduct
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.SampledPowerColumn
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.CompactTrace

/-! # Products of observed power columns at primitive labels

The computed remainder is observed at the same label as both operands.
The binary length of the requested denominator pays for the final precision. -/

set_option autoImplicit false
set_option maxRecDepth 9000
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.Analysis.CyclotomicPowerColumn

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open LeanProofs.IPRA.AnalyticNumberTheory.ReducedResidues (label unit_label)
open CharacterRootObservation (rootSample subst_rootSample)
open CyclotomicProgramTable (cyclotomicRow subst_cyclotomicRow subst_cyclotomicDegree)
open GaussianPolynomialMultiplicationMatrix (slot subst_slot)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono_den)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalMetric (distanceBounded subst_distanceBounded)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRootSchedule (binaryLength binary_length_correct)
open RationalMonicSplitProduct (productRemainder subst_productRemainder)
open RationalStarAlgebraTraceForm (stdCol subst_stdCol)
open TerminalVacuumCyclotomicCompactTrace (compactTerm)
open TerminalVacuumCyclotomicComputedProduct
  (observationCap coefficientBudget productCost paidClock observed_product_dyadic)
open TerminalVacuumCyclotomicMultiplication (coefficients observation)

variable {n : ℕ} {Γ : List (Fm PTm n)}

ipra_subst coefficients {k} [GaussianPolynomialMonicCompanion.subst_values,
  RationalRowSpanGaussianEmbedding.subst_matrix,RationalGaussianEmbedding.subst_embed,
  RationalGaussianEmbedding.subst_scalarZero]
ipra_subst observation {k} [subst_coefficients,TerminalVacuumCyclotomicEvaluation.subst_observed]
ipra_subst paidClock [TerminalVacuumCyclotomicNativeProduct.clock,
  TerminalVacuumCyclotomicNativeResidual.subst_clock,TerminalVacuumCyclotomicPowers.subst_clock,
  productCost,coefficientBudget,observationCap,TerminalVacuumCyclotomicPowers.cap,pw,PTm.subst_num]

def basis (h b : PTm n) := stdCol h (slot h b)

ipra_subst basis [subst_stdCol,subst_slot]

theorem observation_basis (p P j : PTm n) {b h : PTm n} (hb : Γ ⊢[PRAAx] lt b h) :
    Γ ⊢[PRAAx] observation (basis h b) h p P (label P j) ≐ compactTerm p P b j := by
  refine (observation_standard p P (label P j) hb).eqTrans ?_
  have addr := congrAp2 remF (mul_comm (Γ := Γ) (label P j) b) (.eqRefl P)
  unfold TerminalVacuumCyclotomicPowers.observed compactTerm TerminalVacuumCyclotomicCompactTrace.powerSample rem
  ipra_congr (rootSample (var 0) (var 1) (var 2) : PTm 3)
    with [.eqRefl p,.eqRefl P,addr] using [subst_rootSample]

theorem unit_product (G H : PTm n) {P p a Q : PTm n}
    (hP : Γ ⊢[PRAAx] le one P) (ha : Γ ⊢[PRAAx] gcd P a ≐ one)
    (hQ : Γ ⊢[PRAAx] le one Q)
    (hp : Γ ⊢[PRAAx] le (paidClock P G H (binaryLength Q)) p) :
    let h := phi P
    let D := productRemainder (cyclotomicRow P) G H h
    Γ ⊢[PRAAx] distanceBounded (qmul (observation G h p P a) (observation H h p P a))
      (observation D h p P a) one Q := by
  dsimp only
  have e := Common.pos_of_one_le hP
  have act := (Gcd.congrGcd e.eqSymm (.eqRefl a)).eqTrans ha
  ipra_rw [e] at hp using [subst_paidClock]
  refine distance_radius_mono_den hQ (binary_length_correct Q).andE₁ ?_
  ipra_rw [← CyclotomicExactDegree.cyclotomic_degree_phi P hP,e]
    using [subst_distanceBounded,subst_qmul,subst_observation,subst_productRemainder,
      subst_cyclotomicDegree,subst_cyclotomicRow]
  exact observed_product_dyadic (pred P) G H p a (binaryLength Q) act hp

theorem observation_product (G H : PTm n) {P p j Q : PTm n}
    (hP : Γ ⊢[PRAAx] le one P) (hj : Γ ⊢[PRAAx] lt j (phi P))
    (hQ : Γ ⊢[PRAAx] le one Q)
    (hp : Γ ⊢[PRAAx] le (paidClock P G H (binaryLength Q)) p) :
    let h := phi P
    let D := productRemainder (cyclotomicRow P) G H h
    let a := label P j
    Γ ⊢[PRAAx] distanceBounded (qmul (observation G h p P a) (observation H h p P a))
      (observation D h p P a) one Q :=
  unit_product G H hP (unit_label P j hP hj) hQ hp

theorem basis_product {P p j b c Q : PTm n}
    (hP : Γ ⊢[PRAAx] le one P) (hj : Γ ⊢[PRAAx] lt j (phi P))
    (hb : Γ ⊢[PRAAx] lt b (phi P)) (hc : Γ ⊢[PRAAx] lt c (phi P))
    (hQ : Γ ⊢[PRAAx] le one Q)
    (hp : Γ ⊢[PRAAx] le (paidClock P (basis (phi P) b) (basis (phi P) c) (binaryLength Q)) p) :
    let h := phi P
    let D := productRemainder (cyclotomicRow P) (basis h b) (basis h c) h
    Γ ⊢[PRAAx] distanceBounded (qmul (compactTerm p P b j) (compactTerm p P c j))
      (observation D h p P (label P j)) one Q :=
  distance_congr (qmul_congr (observation_basis p P j hb) (observation_basis p P j hc))
    (.eqRefl _) (.eqRefl _) (.eqRefl _)
    (observation_product (basis (phi P) b) (basis (phi P) c) hP hj hQ hp)

#print axioms subst_coefficients
#print axioms subst_observation
#print axioms subst_paidClock
#print axioms basis
#print axioms subst_basis
#print axioms observation_basis
#print axioms unit_product
#print axioms observation_product
#print axioms basis_product

end LeanProofs.IPRA.Analysis.CyclotomicPowerColumn
