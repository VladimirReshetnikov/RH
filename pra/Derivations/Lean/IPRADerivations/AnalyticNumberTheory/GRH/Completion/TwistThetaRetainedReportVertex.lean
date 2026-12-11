import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOrdinaryReportVertex
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderTwistValidity

/-! Read the original nonprincipal report vertex at its inducing
primitive twist and at the strip's doubled-denominator rational coordinates. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaRetainedReportVertex

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open GaussianRationalHorner (positive_product)
open GeneratedExponentTables (count)
open PrimeRemainderTwistOrdinal (table)
open PrimeRemainderTwistValidity (twist_table_live)
open QuadraticRightBoxGrid (centeredVertex)
open RetainedLocalEvaluatorAgreement (centeredQuery)
open RetainedPrimitivePacket (conductor primitiveOrdinal selected_induces induces)
open TwistThetaOrdinaryDirichletClockTransfer (characterInputs)
open TwistThetaOrdinaryReportVertex (character_at_vertex offsetNumerator ordinateNumerator targetDenominator)
open TwistThetaStripMollifierVertex (phaseDenominator)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The inducing twist is live, and its actual Taylor query supplies
the three geometric guards for the retained Mellin comparison. -/
theorem evaluator_at_vertex (q o d J S H i j : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hd : Γ ⊢[PRAAx] Primes.prime d) (odd : Γ ⊢[PRAAx] par d ≐ one)
    (cop : Γ ⊢[PRAAx] gcd (conductor q o) d ≐ one)
    (hS : Γ ⊢[PRAAx] le one S) (left : Γ ⊢[PRAAx] le S (two*i))
    (right : Γ ⊢[PRAAx] le i (two*S)) (hj : Γ ⊢[PRAAx] le j (two*(S*H)))
    (hH : Γ ⊢[PRAAx] le H (J+num 8)) :
    let a := conductor q o
    let e := entry (table a d) (primitiveOrdinal q o)
    let A := offsetNumerator S i
    let D := targetDenominator S
    let B := ordinateNumerator S H j
    let b := phaseDenominator D
    let u := D+two*A
    Γ ⊢[PRAAx] (centeredQuery J u b B.pos B.neg D ≐ centeredVertex J S H i j) ⋏
      le one D ⋏ le (two*A) (num 3*D) ⋏ le (zabs B) (H*D) ⋏
      characterInputs (a*d) e J u b B.pos B.neg D H := by
  intro a e A D B b u
  have selected := selected_induces q o (Common.pos_of_one_le hq) ho
  unfold induces at selected
  ipra_rcases selected as ⟨ha, _, live, _⟩
  have hM := positive_product a d ha (le_trans Common.one_le_two hd.andE₁)
  have he := (twist_table_live a d (primitiveOrdinal q o) ha hd odd cop
    (lt_of_lt_of_le live (le_succ_self _))).andE₁
  exact character_at_vertex (a*d) e J S H i j hM he hS left right hj hH

#print axioms evaluator_at_vertex

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaRetainedReportVertex
