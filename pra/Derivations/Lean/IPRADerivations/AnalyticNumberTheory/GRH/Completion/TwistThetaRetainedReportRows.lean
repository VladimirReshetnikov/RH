import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaPrincipalEulerRow

/-! Restrict the analytic input at a candidate to nonprincipal
characters and to the interior of the report. Both the principal
augmentation and all columns farther right are supplied here. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaRetainedReportRows

open_ipra
open ChangedLevelGridMesh (subst_centeredVertex)
open GeneratedExponentTables (count subst_count)
open QuadraticRightBoxGrid (centeredVertex)
open TwistAuditTransfer (passRow passRows subst_passRow)
open TwistChoiceCount (gammaExponent width)
open TwistChoiceSelection (parameters candidateBit candidate_guards)
open TwistThetaEulerObservation (clock)
open TwistThetaFixedMargin (marginAtWidth subst_marginAtWidth)
open TwistThetaGammaStripChart (factorHeight)
open TwistThetaOrdinaryReportVertex (offsetNumerator targetDenominator)
open TwistThetaOrdinaryRightReportRow (passing_at_level)
open TwistThetaPrimitiveCatalogueWidth (selector selectorData)
open TwistThetaPrincipalEulerRow (passing subst_clock)
open TwistThetaRightGammaUniformWindow (factorCap)
open TwistThetaWidthAnnulus (primeCutoff)
open TwistThetaWidthRefinedScores (widthPrecision)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def retained (q P J ks w B : PTm n) : Fm PTm n :=
  let sh (v : PTm n) := Syn.shift v
  .all (lt (var 0) (count (sh q)) ⟶ passRow (sh q) (sh P) (sh J) (sh ks) (sh w) (sh B) (var 0))

ipra_subst retained [subst_passRow, subst_count, Syn.shift_subst, Syn.subst_shift]

theorem augment (q P J ks w B : PTm n)
    (others : Γ ⊢[PRAAx] retained q P J ks w B)
    (principal : Γ ⊢[PRAAx] passRow q P J ks w B (count q)) :
    Γ ⊢[PRAAx] passRows q P J ks w B := by
  unfold passRows
  unfold retained at others
  ipra_enter [ho] with [principal] using [subst_passRow, subst_count]
  ipra_cases Order.lt_succ_cases ho as [inside, last] with [principal]
  · exact others.allOpen.wk.wk.impE inside
  · ipra_transport principal with [last.eqSymm] using [subst_passRow]

/-- All augmented indices on the far side, at the Euler comparison clock. -/
theorem right_rows (q P V h J ks S H i j : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (prime : Γ ⊢[PRAAx] Primes.prime P)
    (odd : Γ ⊢[PRAAx] par P ≐ one) (cop : Γ ⊢[PRAAx] gcd q P ≐ one)
    (hS : Γ ⊢[PRAAx] le one S) (left : Γ ⊢[PRAAx] le (two*S) i)
    (right : Γ ⊢[PRAAx] le i (num 4*S)) (hj : Γ ⊢[PRAAx] le j (two*(S*H)))
    (hH : Γ ⊢[PRAAx] le H (J+num 8))
    (stage : Γ ⊢[PRAAx] le (RetainedTaylorEvaluationName.clock (clock q V h)) (succ ks)) :
    Γ ⊢[PRAAx] passRows q P J ks (centeredVertex J S H i j) (marginAtWidth q V h) := by
  have hr : Γ ⊢[PRAAx] le (num 8) (clock q V h) := le_trans (by ipra_le!) (le_add_right (num 26) _)
  unfold passRows
  ipra_enter [ho] with [hq, prime, odd, hS, left, right, hj, hH, hr, stage]
    using [AnalyticNumberTheory.Fermat.subst_prime, par, subst_ap2, subst_clock,
      RetainedTaylorEvaluationName.subst_clock, subst_marginAtWidth, subst_centeredVertex]
  ipra_scope o sh Δ shifting [q, P, V, h, J, ks, S, H, i, j]
  have cop' : Δ ⊢[PRAAx] gcd q' P' ≐ one := by
    simpa only [q', P', sh, Fm.shift, Syn.shift, Fm.subst_eq, AnalyticNumberTheory.SievePairSum.subst_gcd',
      one, PTm.subst_succ, PTm.subst_zero] using (cop.shift.wk : Δ ⊢[PRAAx] Fm.shift (gcd q P ≐ one))
  exact passing_at_level q' P' o J' ks' V' h' S' H' i' j' _ hq prime odd cop' ho hS left right hj hH hr stage

/-- On the left it suffices to certify just the original nonprincipal
ordinals. On the right no character estimates are assumed. -/
theorem at_vertex (q a P k V s p z H J ks S i j : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hV : Γ ⊢[PRAAx] le one V)
    (inside : Γ ⊢[PRAAx] le P (primeCutoff q k V))
    (candidate : Γ ⊢[PRAAx] candidateBit P (parameters q a (selectorData q k V s p z)) ≐ one)
    (off : Γ ⊢[PRAAx] inst2 selector P (parameters q a (selectorData q k V s p z)) ≐ zero)
    (hX : Γ ⊢[PRAAx] le (num 768) (q*V)) (hk : Γ ⊢[PRAAx] le (num 16) k)
    (scheduled : Γ ⊢[PRAAx] le (width q k H) V)
    (height : Γ ⊢[PRAAx] le (two*(k+one)*(num 12+num 9*H)) (q*V))
    (cap : Γ ⊢[PRAAx] le (factorCap H) (q*V))
    (threshold : Γ ⊢[PRAAx] le (num 100*pw two (two*gammaExponent (factorHeight H))) ((q*V)*(q*V)))
    (clock₀ : Γ ⊢[PRAAx] le (widthPrecision q k V) p)
    (stage : Γ ⊢[PRAAx] le (RetainedTaylorEvaluationName.clock (clock q V (factorHeight H))) (succ ks))
    (hS : Γ ⊢[PRAAx] le one S) (left : Γ ⊢[PRAAx] le S (two*i)) (right : Γ ⊢[PRAAx] le i (num 4*S))
    (gain : Γ ⊢[PRAAx] le (num 9*targetDenominator S) (k*offsetNumerator S i))
    (hj : Γ ⊢[PRAAx] le j (two*(S*H))) (hH : Γ ⊢[PRAAx] le H (J+num 8)) :
    let w := centeredVertex J S H i j
    let B := marginAtWidth q V (factorHeight H)
    (Γ ⊢[PRAAx] le i (two*S) ⟶ retained q P J ks w B) →
    (Γ ⊢[PRAAx] passRows q P J ks w B) := by
  intro w B others
  ipra_rcases candidate_guards P q a (selectorData q k V s p z) candidate as ⟨prime, _, _, odd, cop⟩
  ipra_cases le_total i (two*S) as [interior, beyond] with [hq, hV, inside, candidate, off, hX, hk,
    scheduled, height, cap, threshold, clock₀, stage, hS, left, right, gain, hj, hH, others, prime, odd, cop]
  · exact augment q P J ks w B (others.impE interior)
      (passing q a P k V s p z H J ks S i j hq hV inside candidate off hX hk scheduled height
        cap threshold clock₀ stage hS left interior gain hj hH)
  · exact right_rows q P V (factorHeight H) J ks S H i j hq prime odd cop hS beyond right hj hH stage

#print axioms augment
#print axioms right_rows
#print axioms at_vertex

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaRetainedReportRows
