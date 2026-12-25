import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.TerminalVacuumCyclotomicCompositeCramer
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicCompositeExactness
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.SlackRemoval.GaussianRationalSlackRemoval

/-! A single paid Cramer query per original coefficient forces the
stored composite remainder to vanish. This supplies the coprimality
step of the native cyclotomic exact-division induction. -/

set_option autoImplicit false
set_option maxHeartbeats 300000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumCyclotomicExactness

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open CyclotomicCompositeDivides (dividesBinomial phiDivides subst_dividesBinomial subst_phiDivides)
open CyclotomicCompositeStage (stage stageCoprime coprimeStages subst_stage)
open CyclotomicExactDegree (cyclotomic_degree_phi)
open CyclotomicExactDivides (cyclotomicExact exactAt subst_cyclotomicExact)
open CyclotomicProgramTable (cyclotomicList cyclotomicDegree subst_cyclotomicList subst_cyclotomicDegree)
open GaussianBalancedRadiusSyntax (coefficient)
open GaussianRationalHorner (qzero canonical)
open GaussianRationalL1 (rawGaussian rawDen raw_den_positive raw_represents)
open GaussianRationalMetric (bounded_zero_norm)
open GaussianRationalPolynomialBuffers (zeros zeros_lookup subst_zeros)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalSlackRemoval (precision slack_removal_at)
open GaussianRationalSyntheticDivision (canonical_coefficient_at)
open TerminalVacuumCyclotomicCompositeRemainder (remainder cost subst_remainder stored actual)
open TerminalVacuumCyclotomicPrimitiveCramer (coefficientCap)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The fixed coefficient vanishes at the explicit slack-removal
precision computed from its original rational denominator. -/
theorem coefficient_zero (k d i : PTm n)
    (small : Γ ⊢[PRAAx] lt (succ d) (succ k)) (divides : Γ ⊢[PRAAx] dvd (succ d) (succ k))
    (hexact : Γ ⊢[PRAAx] cyclotomicExact k) (h : Γ ⊢[PRAAx] dividesBinomial (stage k (succ d)) k)
    (hi : Γ ⊢[PRAAx] lt i (phi (succ d))) :
    Γ ⊢[PRAAx] coefficient (remainder k d) (pred (phi (succ d))) i ≐ qzero := by
  let P := succ d
  let R := remainder k d
  let m := phi P
  let c := coefficient R (pred m) i
  let B := coefficientCap P (cost k d)
  let t := precision c zero one B
  have hP : Γ ⊢[PRAAx] le one P := Common.one_le_succ d
  have hm := Common.one_le_of_pos (AnalyticNumberTheory.Order.phi_pos (Common.pos_of_one_le hP))
  have lengthEq := (stored (Γ := Γ) k d).andE₁.eqTrans (cyclotomic_degree_phi P hP)
  have address := lt_congr (.eqRefl _) (lengthEq.eqSymm)
    (lt_congr (.eqRefl _) (Common.pos_of_one_le hm).eqSymm
      (Order.lt_succ_of_le (Common.monus_le_self (pred m) i)))
  have canonical : Γ ⊢[PRAAx] canonical c := canonical_coefficient_at R (monus (pred m) i) (stored k d).andE₂ address
  have close := TerminalVacuumCyclotomicCompositeCramer.coefficient_bound k d i t small divides hexact h hi
  have zeroBound := slack_removal_at c zero one B (le_refl _)
    (bound_congr (.eqRefl _) (by ipra_ring) (one_mul (pw two t)).eqSymm close)
  exact GaussianRationalFiniteRoots.canonical_zero_of_norm_zero c canonical
    (bounded_zero_norm c (rawGaussian c) (rawDen c) one (raw_den_positive c) (le_refl _) (raw_represents c) zeroBound)

/-- Exact vanishing of the original stored remainder, as a statement
about its list code. -/
theorem exact_remainder (k d : PTm n)
    (small : Γ ⊢[PRAAx] lt (succ d) (succ k)) (divides : Γ ⊢[PRAAx] dvd (succ d) (succ k))
    (hexact : Γ ⊢[PRAAx] cyclotomicExact k) (h : Γ ⊢[PRAAx] dividesBinomial (stage k (succ d)) k) :
    Γ ⊢[PRAAx] remainder k d ≐ zeros (cyclotomicDegree (succ d)) := by
  let W := CyclotomicExactDivides.cyclotomicMonic d
  let Q := TerminalVacuumCyclotomicCompositeCofactor.quotient k (succ d)
  let m := cyclotomicDegree (succ d)
  refine CyclotomicExactRemainder.sequence_ext _ _ m _ _ (remainder k d) (zeros m)
    (GaussianRationalMonicReduction.remainder_succ W Q m (succ (succ k))) (.eqRefl _) ?_
  ipra_enter [hi] with [small,divides,hexact,h] using [m,subst_remainder,subst_cyclotomicDegree,
    subst_zeros,subst_entry,subst_stage,subst_cyclotomicExact,subst_dividesBinomial,rem]
  ipra_scope i sh Δ shifting [k,d]
  let P := succ d'
  let N := pred (phi P)
  let j := monus N i
  let R := remainder k' d'
  have hP : Δ ⊢[PRAAx] le one P := Common.one_le_succ d'
  have positive := AnalyticNumberTheory.Order.phi_pos (Common.pos_of_one_le hP)
  have phiRead := cyclotomic_degree_phi P hP
  have hiN : Δ ⊢[PRAAx] le i N := Order.le_of_lt_succ (lt_congr (.eqRefl _) (phiRead.eqTrans positive) hi)
  have hj := lt_congr (.eqRefl _) positive.eqSymm (Order.lt_succ_of_le (Common.monus_le_self N i))
  have zeroAt := coefficient_zero k' d' j small divides hexact h hj
  exact ((entry_congr (.eqRefl R) (Common.monus_monus_of_le hiN).eqSymm).eqTrans zeroAt).eqTrans
    (zeros_lookup _ _ hi).eqSymm

/-- The original stage coprimality premise follows from exactness
strictly below the ambient conductor. -/
theorem stage_coprime (k D : PTm n) : Γ ⊢[PRAAx] stageCoprime k D := by
  unfold stageCoprime
  ipra_enter [hexact,hD,small,divides,h]
  let Δ := dividesBinomial (stage k D) k :: (rem (succ k) D ≐ zero) :: lt D (succ k) ::
    le two D :: cyclotomicExact k :: Γ
  have shape := Common.pos_of_one_le (le_trans (le_succ_self one) hD)
  have div : Δ ⊢[PRAAx] dvd (succ (pred D)) (succ k) :=
    (congrAp2 remF (.eqRefl _) shape.eqSymm).eqTrans divides
  have prev : Δ ⊢[PRAAx] dividesBinomial (stage k (succ (pred D))) k := by
    ipra_eqSubst (dividesBinomial (stage (Syn.shift k) (var 0)) (Syn.shift k)) using shape, h
  have parts : Δ ⊢[PRAAx] phiDivides (stage k (succ (pred D))) (cyclotomicList (succ (pred D))) k := by
    rw [actual]
    exact exact_remainder k (pred D) (lt_congr shape (.eqRefl _) small) div hexact prev
  ipra_eqSubst (phiDivides (stage (Syn.shift k) (var 0)) (cyclotomicList (var 0)) (Syn.shift k))
    using shape.eqSymm, parts

theorem coprime_stages : Γ ⊢[PRAAx] coprimeStages := by
  unfold coprimeStages
  ipra_enter
  exact stage_coprime (var 1) (var 0)

/-- All computed cyclotomic divisions are exact in iPRA. -/
theorem exact_through (P : PTm n) : Γ ⊢[PRAAx] cyclotomicExact P :=
  CyclotomicCompositeLevel.cyclotomic_exact P coprime_stages

/-- Exact cyclotomic division at the actual requested conductor. -/
theorem exact_at (k : PTm n) : Γ ⊢[PRAAx] exactAt k :=
  CyclotomicCompositeLevel.exact_at k coprime_stages

#print axioms exact_remainder
#print axioms coprime_stages
#print axioms exact_through
#print axioms exact_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumCyclotomicExactness
